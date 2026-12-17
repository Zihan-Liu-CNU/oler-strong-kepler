module

public import Oler.PowerComplete
public import Oler.Attained
public import Verified.Archive
public import Verified.Scores
public import Kepler.Graphs.StaticPeel.StaticCapstoneBridge
public import Kepler.LP.StaticBridge.AllHlpS7Static
public import Kepler.Nli.Assembly.NliLp
public import Kepler.Nli.Assembly.NliTskCell3
public import Kepler.Nli.Assembly.NliRest
public import Kepler.Nli.Assembly.NliOx

/-! Theorem 1.1 uses the local estimates below. The full Kepler density
theorem and the terminal nonlinear estimates are unnecessary here. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Oler
open Kepler.Assembly

theorem weighted_kissing : WeightedKissing :=
  KeplerLink.weighted_of_archive
    Kepler.Graphs.StaticPeel.static_tame_classification_s7
    Kepler.Text.LP.DenseCore.goodListArchiveS7
    (fun V hf ⟨hlp, hm, L, hL, iso⟩ =>
      Kepler.LP.StaticBridge.lpArchiveCertificatesTightS7Static hlp hm V hf L hL iso)
    nliLpIneqs
    Kepler.Text.Local.JejtvgbDirect.lp_main_estimate_proved

theorem saturated_scores : SaturatedScores Marchal.hminus :=
  KeplerLink.scores ⟨nliCell3Bank, nliTskBank, nliGrkBank, nliPackNonlinearRest⟩ nliOx3q1h

theorem theorem11 : Theorem11 :=
  Power.of_scores weighted_kissing saturated_scores

theorem theorem11_max : MaxForm :=
  theorem11_iff_max.mp theorem11

end Oler
