module
public import Sharp.ScalarRisk29NoiseScaled
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory ProbabilityTheory
open scoped BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000

namespace ScalarRisk

theorem noise_linear_memLp {q : ℕ} (a : Space q) :
    MemLp (fun w : Space q => a ⬝ᵥ w) 2 (noiseMeasure q) := by
  classical
  have hcoord : ∀ i : Fin q,
      MemLp (fun w : Space q => a i * w i) 2 (noiseMeasure q) := by
    intro i
    have h := (memLp_id_gaussianReal (μ := (0:ℝ)) (v := (2:ℝ).toNNReal)
      ((2:ℝ).toNNReal)).const_mul (a i)
    have hp := h.comp_measurePreserving
      (measurePreserving_eval (fun _ : Fin q => scalarGaussian) i)
    convert hp using 1
    ext w
    simp [id_eq, mul_comm]
    all_goals norm_num [noiseMeasure, scalarGaussian]
  have hsum : ∀ s : Finset (Fin q),
      MemLp (fun w : Space q => ∑ i ∈ s, a i * w i) 2 (noiseMeasure q) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        simp
    | @insert i s his hs =>
        convert (hcoord i).add hs using 1
        ext w
        simp [Finset.sum_insert, his]
  simpa [dotProduct] using hsum Finset.univ

end ScalarRisk
end
end Landau.Sharp
