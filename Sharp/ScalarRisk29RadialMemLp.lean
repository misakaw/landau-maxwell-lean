module
public import Sharp.ScalarRisk29LinearScaled
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory ProbabilityTheory
open scoped BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000

namespace ScalarRisk

theorem noise_radius_memLp (q : ℕ) :
    MemLp (fun w : Space q => r2 w) 2 (noiseMeasure q) := by
  classical
  have hs : MemLp (fun z : ℝ => z^2) 2 scalarGaussian := by
    apply (memLp_two_iff_integrable_sq (by fun_prop)).2
    have h := integrable_pow_of_mem_interior_integrableExpSet
      (X := id) (μ := scalarGaussian) (by simp [scalarGaussian]) 4
    convert h using 1
    ext z
    simp [id_eq]
    ring
  have hcoord : ∀ i : Fin q,
      MemLp (fun w : Space q => (w i)^2) 2 (noiseMeasure q) := by
    intro i
    have h := hs.comp_measurePreserving
      (measurePreserving_eval (fun _ : Fin q => scalarGaussian) i)
    convert h using 1
    ext w
    rfl
    rfl
  have hsum : ∀ s : Finset (Fin q),
      MemLp (fun w : Space q => ∑ i ∈ s, (w i)^2) 2 (noiseMeasure q) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s his hs' =>
        convert (hcoord i).add hs' using 1
        ext w
        simp [Finset.sum_insert, his]
  simpa [r2] using hsum Finset.univ

theorem scaled_radial_residual_memLp {q : ℕ} {S : ℝ} (hS : 0 < S) :
    MemLp (fun w : Space q =>
      (r2 (Real.sqrt (S/2) • w) - S*(q:ℝ))/2) 2 (noiseMeasure q) := by
  have hscale : (Real.sqrt (S/2))^2 = S/2 := by
    rw [Real.sq_sqrt (by positivity)]
  have hscaled : MemLp (fun w : Space q => r2 (Real.sqrt (S/2) • w)) 2
      (noiseMeasure q) := by
    convert (noise_radius_memLp q).const_mul ((Real.sqrt (S/2))^2) using 1
    ext w
    rw [r2_smul]
  have hconst : MemLp (fun _ : Space q => S*(q:ℝ)) 2 (noiseMeasure q) :=
    memLp_const _
  convert (hscaled.sub hconst).const_mul (1/2) using 1
  ext w
  simp only [Pi.sub_apply]
  ring

end ScalarRisk
end
end Landau.Sharp
