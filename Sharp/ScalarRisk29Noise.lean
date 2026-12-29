module
public import Sharp.ScalarRisk29GaussianMoments
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory ProbabilityTheory
open scoped BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000

namespace ScalarRisk

def noiseMeasure (q : ℕ) : Measure (Space q) :=
  Measure.pi (fun _ : Fin q => gaussianReal (0:ℝ) (2:ℝ).toNNReal)

instance noiseMeasure_probability (q : ℕ) : IsProbabilityMeasure (noiseMeasure q) := by
  unfold noiseMeasure
  infer_instance

theorem noise_linear_variance {q : ℕ} (a : Space q) :
    Var[fun w : Space q => a ⬝ᵥ w; noiseMeasure q] = 2 * r2 a := by
  classical
  let ν : Measure ℝ := gaussianReal (0:ℝ) (2:ℝ).toNNReal
  have hmem : ∀ i : Fin q, MemLp (fun z : ℝ => a i * z) 2 ν := by
    intro i
    have h := memLp_id_gaussianReal (μ := (0:ℝ)) (v := (2:ℝ).toNNReal)
      ((2:ℝ).toNNReal)
    simpa [ν, id_eq] using h.const_mul (a i)
  have hvar : Var[id; ν] = 2 := by
    rw [show ν = gaussianReal (0:ℝ) (2:ℝ).toNNReal by rfl,
      variance_id_gaussianReal]
    norm_num
  have hsum := variance_sum_pi (μ := fun _ : Fin q => ν)
    (X := fun i z => a i * z) hmem
  calc
    Var[fun w : Space q => a ⬝ᵥ w; noiseMeasure q] =
        Var[∑ i : Fin q, fun w : Space q => a i * w i; Measure.pi (fun _ : Fin q => ν)] := by
      congr 1
      ext w
      simp [dotProduct]
    _ = ∑ i : Fin q, Var[fun z : ℝ => a i * z; ν] := hsum
    _ = 2 * r2 a := by
      calc
        _ = ∑ i : Fin q, (a i)^2 * Var[id; ν] := by
          apply Finset.sum_congr rfl
          intro i hi
          simpa [id_eq] using (variance_const_mul (a i) id ν)
        _ = 2 * r2 a := by
          rw [hvar]
          change (∑ i : Fin q, a i ^ 2 * 2) = 2 * ∑ i : Fin q, a i ^ 2
          calc
            _ = ∑ i : Fin q, 2 * a i ^ 2 := by
              apply Finset.sum_congr rfl
              intro i hi
              ring
            _ = 2 * ∑ i : Fin q, a i ^ 2 := by rw [← Finset.mul_sum]

end ScalarRisk
end
end Landau.Sharp
