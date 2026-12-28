module
public import Sharp.TriMoment28Cold
public import Sharp.TriMoment28Range
@[expose] public section
namespace Landau.Sharp.TriMoment
noncomputable section
open Digits.Uni
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

open Set Filter Topology
variable {h q c : ℝ} {ι : Type}

namespace Rotation
open scoped Matrix MatrixOrder

variable {a δ η : ℝ}

/-- A pure rank one Gaussian increment and the perturbation from restoring the split
of the transverse temperatures, expressed in the frame of the suffix rotation. -/
def increment (a c : ℝ) : TriGauss.Mat := a • (1 : TriGauss.Mat) + c • source

def distortion (η c θ : ℝ) : TriGauss.Mat := cold θ * ((η*c) • splitCold) * (cold θ)ᵀ

theorem forcing_le (hq : q ∈ Ioc (0:ℝ) 1) (hh : h ∈ Icc (0:ℝ) 1) :
    forcing q h ≤ 1-rho h^2 := by
  have hm : rho h ≤ 1 :=
    pow_le_one₀ (sub_nonneg.mpr hh.2) (sub_le_self _ hh.1)
  have hu : rho h^2 ≤ 1 := pow_le_one₀ (show 0 ≤ rho h by unfold rho; positivity) hm
  have hz := sub_nonneg.mpr hu
  have ht : q^12 ≤ 1 := pow_le_one₀ hq.1.le hq.2
  have hr : q^12*rho h^2*(1+rho h^2) ≤ 2 :=
    mul_le_of_le_one_left (by positivity) ((mul_le_of_le_one_left (sq_nonneg _) ht).trans hu) |>.trans
      (by linarith only [hu])
  unfold forcing
  linarith only [mul_le_mul_of_nonneg_right hr hz]

theorem split_le (ha : c ≤ a) (hc : 0 ≤ c) (hη : |η| ≤ δ/2) :
    (η*c) • splitCold ≤ (δ/3) • increment a c := by
  have hd : 0 ≤ δ := by linarith only [(abs_nonneg η).trans hη]
  have h₀ := mul_nonneg hd (sub_nonneg.mpr ha)
  have h₁ := mul_le_mul_of_nonneg_right (abs_le.mp hη).1 hc
  have h₂ := mul_le_mul_of_nonneg_right (abs_le.mp hη).2 hc
  have he : (δ/3) • increment a c - (η*c) • splitCold = Matrix.diagonal
      ![δ/3*(a-c),δ/3*(a+c/2)+η*c,δ/3*(a+c/2)-η*c] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [increment,source,splitCold,Matrix.diagonal_apply,Matrix.one_apply] <;> ring
  apply Matrix.le_iff.mpr
  rw [he]
  apply Matrix.PosSemidef.diagonal
  intro i
  fin_cases i <;> simp <;> linarith only [h₀,h₁,h₂]

theorem caged_increment (ha : c ≤ a) (hc : 0 ≤ c) (hη : |η| ≤ δ/2) (θ : ℝ) :
    Caged (δ/3) (increment a c) (distortion η c θ) := by
  have hu := split_le ha hc (show |-η| ≤ δ/2 by rwa [abs_neg])
  have hb : Caged (δ/3) (increment a c) ((η*c) • splitCold) := by
    rw [neg_mul,neg_smul] at hu
    exact ⟨by rw [neg_smul];exact neg_le.mp hu,split_le ha hc hη⟩
  have hs := hb.transport (cold θ)
  have he : cold θ * increment a c * (cold θ)ᵀ = increment a c := by
    unfold increment
    rw [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.mul_smul,Matrix.smul_mul,
      Matrix.smul_mul,Matrix.mul_one,cold_right,cold_source]
  rw [he] at hs
  exact hs

end Rotation

#print axioms Rotation.caged_increment
#print axioms Rotation.forcing_le

end
end Landau.Sharp.TriMoment
