# A Sharp Oler Inequality and the Strong Kepler Conjecture in ℝ³

**Zihan Liu** · Capital Normal University · December 17, 2026

[Read the paper (PDF)](A%20Sharp%20Oler%20Inequality%20and%20the%20Strong%20Kepler%20Conjecture%20in%20R%5E3.pdf) · [Check the numerical bounds](#check-the-numerical-bounds) · [Verify the Lean proofs](#verify-the-lean-proofs)

The paper uses a finite local balance to bound the number of separated points in a convex body and the volume fraction of congruent balls packed inside a ball. This repository contains the paper, Lean 4 proofs of Theorems 1.1 and 1.2, and a standalone Python script for the arithmetic in Appendix A.

## Theorem 1.1 · A sharp Oler inequality

Let $K$ be a convex body in $\mathbb{R}^3$ with volume $V(K)$ and surface area $S(K)$. Let $N_K(t)$ be the maximum number of points in $tK$ with pairwise distances at least one. For $t \ge 1$,

$$
N_K(t) \le \sqrt{2}\,V(K)t^3 + \frac{S(K)}{\sqrt{3}}\,t^2 + O_K\!\left(t^{5/3}\right).
$$

The implied constant can be chosen uniformly for bodies lying between two concentric balls of fixed positive radii. For a fixed convex polytope, the remainder improves to $O_K(t)$. The regular tetrahedron in Example 1.3 shows that the surface coefficient and the order of the polytope remainder are sharp.

[Full.lean](Full.lean) proves `Oler.theorem11` and its maximum-cardinality formulation `Oler.theorem11_max`. [Check.lean](Check.lean) also states the general, uniform, and polytope bounds directly in Mathlib terms.

## Theorem 1.2 · The Euclidean strong Kepler bound

Suppose a ball in $\mathbb{R}^3$ contains $N \ge 2$ congruent balls of positive radius with pairwise disjoint interiors. Each small ball must lie entirely inside the container. The fraction $\delta$ of the container's volume occupied by their union satisfies

$$
\delta < \frac{\pi}{\sqrt{18}}\,\frac{1}{1+\frac{1}{500N^{1/3}}} < \frac{\pi}{\sqrt{18}}.
$$

[StrongKepler.lean](StrongKepler.lean) proves the closed-ball statement (`Oler.theorem12`), the open-ball version (`Oler.theorem12_open`), and the strict density bound (`Oler.euclidean_strong_kepler`).

The Lean proof uses the weighted kissing bound and local cell scores to construct a finite mesh. A cap estimate with coefficient $0.103$ gives $N + \frac{S(U)}{400} \le \sqrt{2}\,V(U \cap D)$. Radial projection onto the sphere of radius $\frac{3T}{4}$ replaces the final isoperimetric step in Section 11. The constant and both strict inequalities agree with the paper.

The file also proves equations (11.1)–(11.3) and their sum separately in `Oler.Strong.eq11_1`, `eq11_2`, `eq11_3`, and `paper_sum`. It uses the closed container to define the exterior caps and normalizes Mathlib's two-dimensional Hausdorff measure by $\frac{\pi}{4}$.

## Check the numerical bounds

Run [verify_oler.py](verify_oler.py) from the repository root with **Python 3.9 or later**. It uses only the standard library.

```bash
python3 verify_oler.py
```

The script uses outward-rounded interval arithmetic to check the scalar comparisons in Appendix A and reproduce all six rows of Table 1. The expected final line is

```text
All six rows passed. Smallest printed margin: 0.00262.
```

This check covers the numerical inequalities only. The geometric arguments are part of the Lean project.

## Verify the Lean proofs

Install **Git**, **elan**, and **Python 3.10 or later**. The project pins [Lean 4.37.0](lean-toolchain) and [Mathlib v4.37.0](lakefile.toml). From the repository root, run

```bash
python3 verify.py --fetch --jobs 1
```

The first build can take several hours. Omit `--fetch` if the required Mathlib cache is already available. Increase `--jobs` to build more modules in parallel. Rerunning the command reuses completed modules whose inputs have not changed.

[verify.py](verify.py) performs four checks. Its progress messages are in Chinese.

1. Check the import graph and compare the SHA-256 hashes of 2,124 certificate sources with [certificates.sha256](certificates.sha256).
2. Build all 2,968 project modules from source, including the [Kepler](Kepler/) modules.
3. Replay the 201 local modules with `leanchecker` across [Oler](Oler/), [Verified](Verified/), [Full.lean](Full.lean), and [StrongKepler.lean](StrongKepler.lean).
4. Run [Check.lean](Check.lean) and audit the axiom dependencies of 13 declarations. The only permitted axioms are `propext`, `Classical.choice`, and `Quot.sound`.

<details>
<summary>Check only the new proof of Theorem 1.2 in an existing Lake build</summary>

If you have already built Theorem 1.1 with Lake using the same dependency versions, place [StrongKepler.lean](StrongKepler.lean) at the root of that project and run

```bash
lake env lean StrongKepler.lean
```

This checks only the additional proof. Lake and `verify.py` use separate build directories.

</details>

## Acknowledgments

The Kepler source files and certificates come from Zhuo Zhang's [*The Kepler Conjecture in Lean 4*](https://github.com/lispc/kepler-lean4/tree/d1f95e83e47f054fac3e2f7f0be216213e1c0c13) (version 2.0.0). The repository includes the upstream [MIT license](Kepler-LICENSE.txt) and [citation metadata](Kepler-CITATION.cff).

Page 26 of the paper describes the use of generative AI in the mathematical work, manuscript, and formalization.
