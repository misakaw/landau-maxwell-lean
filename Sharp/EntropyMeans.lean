module
public import Sharp.Scores
public import Landau.EntropyBalance
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

variable {d : ℕ} {ν : Curve d} {r s t : ℝ}

theorem entropy_mean (hv : MomentFlow ν) (hrs : Rescaling r s) (ht : 0 ≤ t) :
    Mean (law (logMix (ν t) r s)) (entropyValue ν r s t) (logMix (ν t) r s) := by
  have hn : Standard (ν t) := hv.normal t ht
  let _ := hn.prob
  have hs : 0 < s := hrs.2.1
  have hu : ContDiff ℝ ∞ (logMix (ν t) r s) := smooth_logMix (ν t) r hs
  have hi : Integrable (fun x => mix (ν t) r s x * logMix (ν t) r s x) volume :=
    entropy_slice_integrable (ν t) hn r hs
  refine ⟨?_, ?_⟩
  · rw [law_integrable hu]
    simp_rw [exp_logMix (ν t) r hs]
    simpa [flowDensity, flowLog] using hi
  · rw [law_integral hu]
    simp_rw [exp_logMix (ν t) r hs]
    rfl

theorem score_mem {d : ℕ} {ν : Curve d} {r s t : ℝ} (hv : MomentFlow ν)
    (hrs : Rescaling r s) (ht : 0 ≤ t) (i : Fin d) :
    MemLp (D i (logMix (ν t) r s)) 2 (law (logMix (ν t) r s)) := by
  have hn : Standard (ν t) := hv.normal t ht
  let _ := hn.prob
  have hu : ContDiff ℝ ∞ (logMix (ν t) r s) := smooth_logMix (ν t) r hrs.2.1
  exact (Envelope.score ν r i hrs.2.1).enlarge.square_mem ht hn hrs.2.1
    (smooth_D i hu).continuous

end
end Landau.Sharp
