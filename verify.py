"""Check the proofs with bounded concurrency. No saved log is used as evidence."""
import argparse
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from graphlib import TopologicalSorter
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
LAKE = os.getenv("OLER_LAKE", "lake")
os.environ["LEAN_NUM_THREADS"] = "1"


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def run(*args, env=None):
    p = subprocess.run(args, cwd=ROOT, env=env, text=True, encoding="utf8",
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    require(p.returncode == 0, f"{args[0]} failed ({p.returncode})\n{p.stdout[-4000:]}")
    return p.stdout.strip()


def digest(path):
    h = sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def imports(path):
    depth = 0
    with path.open(encoding="utf8") as f:
        for line in f:
            text = ""
            for s in re.split(r"(/-|-/|--)", line):
                if s == "/-":
                    depth += 1
                elif s == "-/" and depth:
                    depth -= 1
                elif s == "--" and not depth:
                    break
                elif not depth:
                    text += s
            if text.strip() in ("", "module", "prelude"):
                continue
            m = re.fullmatch(r"(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([\w.']+)", text.strip())
            if not m:
                break
            yield m[1]


def source(m):
    return ROOT / (m.replace(".", "/") + ".lean")


def project():
    graph, mathlib = {}, set()
    def visit(m):
        if m in graph:
            return
        graph[m] = []
        for n in imports(source(m)):
            if n.startswith("Mathlib."):
                mathlib.add(n)
            elif not n.startswith("Lean."):
                graph[m].append(n)
                visit(n)
    visit("StrongKepler")
    vendor = {m for m in graph if m.startswith("Kepler.")}
    certs = (ROOT / "certificates.sha256").read_text().splitlines()
    require((len(graph), len(vendor), len(certs)) == (2968, 2767, 2124), "Unexpected project size")
    seen = set()
    for row in certs:
        h, name = row.split()
        m = name.removesuffix(".lean").replace("/", ".")
        require(m in vendor and m not in seen and digest(source(m)) == h, "Bad certificate " + name)
        seen.add(m)
    print("1/4  已核对 2,124 份证书源码及主定理的导入关系。", flush=True)
    return graph, vendor, sorted(mathlib)


def build(graph, out, env, jobs):
    """Recompile a module when its source or the fingerprint of an import changes."""
    keys = {}
    base = digest(ROOT / "lean-toolchain") + digest(ROOT / "lake-manifest.json")
    def check(m):
        obj = out / (m.replace(".", "/") + ".olean")
        stamp = obj.with_suffix(".sha256")
        if m not in ("Full", "StrongKepler") and obj.exists() and stamp.exists() and stamp.read_text() == keys[m] + digest(obj):
            return
        stamp.unlink(missing_ok=True)
        obj.parent.mkdir(parents=True, exist_ok=True)
        run("lean", "-j1", "-o", obj, source(m).relative_to(ROOT), env=env)
        stamp.write_text(keys[m] + digest(obj))
    queue = TopologicalSorter(graph)
    queue.prepare()
    ready, active = [], {}
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        while queue.is_active():
            ready.extend(queue.get_ready())
            while ready and len(active) < jobs:
                m = ready.pop()
                data = base + digest(source(m)) + "".join(keys[n] for n in graph[m])
                keys[m] = sha256(data.encode()).hexdigest()
                active[pool.submit(check, m)] = m
            for f in wait(active, return_when=FIRST_COMPLETED).done:
                f.result()
                queue.done(active.pop(f))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fetch", action="store_true", help="fetch the required Mathlib cache")
    parser.add_argument("--jobs", default=1, type=int, help="maximum simultaneous Lean processes")
    args = parser.parse_args()
    require(args.jobs > 0, "--jobs must be positive")
    graph, vendor, deps = project()
    if args.fetch:
        run(LAKE, "exe", "cache", "get", *deps)
    version = run(LAKE, "env", "lean", "--version")
    require("version 4.37.0," in version, "Expected Lean 4.37.0")
    out = ROOT / ".lake" / "source" / "lib"
    out.mkdir(parents=True, exist_ok=True)
    env = os.environ.copy()
    standard = (ROOT / ".lake/build/lib/lean").resolve()
    info = run(LAKE, "env", sys.executable, "-c",
               "import os,json;print(json.dumps([os.environ['PATH'],os.environ['LEAN_PATH']]))")
    env["PATH"], path = json.loads(info.splitlines()[-1])
    other = [p for p in path.split(os.pathsep) if p and (ROOT / p).resolve() != standard]
    env["LEAN_PATH"] = os.pathsep.join([str(out)] + other)
    print("2/4  从源码构建 2,968 个模块，已完成且未变的模块可续用。", flush=True)
    build(graph, out, env, args.jobs)
    print("3/4  重放本地证明，检查定理 1.1、定理 1.2 和第 11 节的三项不等式。", flush=True)
    replay = run("leanchecker", "--verbose", "Oler", "Verified", "Full", "StrongKepler", env=env)
    require(set(re.findall(r"^replaying (\S+)", replay, re.M)) == set(graph) - vendor,
            "Incomplete replay")
    report = run("lean", "-j1", "Check.lean", env=env)
    names = {"Oler.theorem11", "Oler.theorem11_max", "Statement.general", "Statement.uniform", "Statement.polytope",
             "Oler.strong_normalized", "Oler.theorem12", "Oler.theorem12_open", "Oler.euclidean_strong_kepler",
             "Oler.Strong.eq11_1", "Oler.Strong.eq11_2", "Oler.Strong.eq11_3", "Oler.Strong.paper_sum"}
    found = re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]", report, re.M)
    require({n for n, a in found} == names and all(set(map(str.strip, a.split(","))) <= AXIOMS for n, a in found),
            "Unexpected axiom report\n" + report)
    print("4/4  通过。公理依赖仅含 propext、Classical.choice、Quot.sound。")


if __name__ == "__main__":
    main()
