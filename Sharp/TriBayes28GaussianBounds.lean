module
public import Sharp.TriBayes28GaussianCompatibility
public import Mathlib.Topology.Compactness.Compact
public import Landau.WalkAffine
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Filter Topology Set
open scoped Matrix ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace TriBayes

private theorem positive_quadratic_coercive3 {A : TriGauss.Mat}
    (hA : A.PosDef) : ∃ c : ℝ, 0 < c ∧
      ∀ z : Point3, c * r2 z ≤ vdot z (A *ᵥ z) := by
  let sphere : Set Point3 := {z | r2 z = 1}
  let box : Set Point3 := {z | ∀ i, z i ∈ Set.Icc (-1 : ℝ) 1}
  have hbox : IsCompact box := by
    exact isCompact_pi_infinite (fun _ => isCompact_Icc)
  have hsphereClosed : IsClosed sphere := by
    apply isClosed_eq
    · fun_prop
    · exact continuous_const
  have hsphereSub : sphere ⊆ box := by
    intro z hz i
    have hi : (z i)^2 ≤ r2 z := by
      unfold r2
      exact Finset.single_le_sum (fun k hk => sq_nonneg (z k)) (Finset.mem_univ i)
    rw [hz] at hi
    constructor <;> nlinarith
  have hsphereCompact : IsCompact sphere := hbox.of_isClosed_subset hsphereClosed hsphereSub
  let q : Point3 → ℝ := fun z => vdot z (A *ᵥ z)
  have hqcont : Continuous q := by
    dsimp [q, vdot]
    fun_prop
  have hqpos : ∀ z ∈ sphere, 0 < q z := by
    intro z hz
    have hz0 : z ≠ 0 := by
      intro h
      subst z
      simp [sphere, r2] at hz
    have hp := hA.dotProduct_mulVec_pos hz0
    simpa [q, vdot, dotProduct] using hp
  obtain ⟨c, hc, hcb⟩ := hsphereCompact.exists_forall_le' hqcont.continuousOn hqpos
  refine ⟨c, hc, fun z => ?_⟩
  by_cases hz : z = 0
  · subst z
    simp [r2, vdot]
  · have hnorm : 0 < r2 z := by
      have hnonneg := r2_nonneg z
      by_contra hnot
      have hz2 : r2 z = 0 := le_antisymm (by linarith) hnonneg
      have hcoord : ∀ i, z i = 0 := by
        intro i
        have hi : (z i)^2 ≤ r2 z := by
          unfold r2
          exact Finset.single_le_sum (fun k hk => sq_nonneg (z k)) (Finset.mem_univ i)
        rw [hz2] at hi
        nlinarith [sq_nonneg (z i)]
      exact hz (funext hcoord)
    let v : Point3 := (Real.sqrt (r2 z))⁻¹ • z
    have hvSphere : v ∈ sphere := by
      dsimp [sphere, v]
      rw [r2_smul, inv_pow, Real.sq_sqrt (le_of_lt hnorm)]
      field_simp [hnorm.ne']
    have hqScale : q v = (Real.sqrt (r2 z))⁻¹ ^ 2 * q z := by
      dsimp [q, v]
      simp [vdot, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      ring
    have hqNorm : q v = q z / r2 z := by
      rw [hqScale]
      have hfactor : (Real.sqrt (r2 z))⁻¹ ^ 2 = (r2 z)⁻¹ := by
        rw [inv_pow, Real.sq_sqrt (le_of_lt hnorm)]
      rw [hfactor, div_eq_mul_inv]
      ring
    have hmin := hcb v hvSphere
    rw [hqNorm] at hmin
    have hmul := mul_le_mul_of_nonneg_right hmin (le_of_lt hnorm)
    have hcancel : (q z / r2 z) * r2 z = q z := by field_simp [hnorm.ne']
    rw [hcancel] at hmul
    nlinarith

theorem gaussian_normal_hasEnvelope3 {P : TriGauss.Mat} (hP : P.PosDef)
    (Y : Point3) : HasGaussianEnvelope3 (TriGauss.normal P Y) := by
  obtain ⟨c, hc, hq⟩ := positive_quadratic_coercive3 (hP.inv)
  let C₀ : ℝ := gauss 1 (0 : Point3) / Real.sqrt P.det
  let amp : ℝ := C₀ * Real.exp (c * r2 Y / 2)
  have hgauss : 0 < gauss 1 (0 : Point3) := gauss_pos (x := (0 : Point3)) (by norm_num)
  have hdet : 0 < P.det := hP.det_pos
  have hroot : 0 < Real.sqrt P.det := Real.sqrt_pos.mpr hdet
  have hC₀ : 0 < C₀ := by dsimp [C₀]; exact div_pos hgauss hroot
  have hamp : 0 < amp := by dsimp [amp]; positivity
  refine ⟨c/4, amp, by positivity, le_of_lt hamp, fun X => ?_⟩
  have hdisp : (r2 X)/2 - r2 Y ≤ r2 (X-Y) := by
    have htri := Walk.r2_triangle (X-Y) Y
    have heq : (X-Y)+Y = X := by ext i; simp
    rw [heq] at htri
    nlinarith [htri]
  have hquad : c * ((r2 X)/2-r2 Y) ≤
      vdot (X-Y) (P⁻¹ *ᵥ (X-Y)) := by
    exact (mul_le_mul_of_nonneg_left hdisp hc.le).trans (hq (X-Y))
  have hexp : Real.exp (-(vdot (X-Y) (P⁻¹ *ᵥ (X-Y)))/2) ≤
      Real.exp (-(c/4)*r2 X + c*r2 Y/2) := by
    apply Real.exp_le_exp.mpr
    nlinarith [hquad]
  have hnormalNonneg : 0 ≤ TriGauss.normal P Y X := (TriGauss.normal_pos hP Y X).le
  calc
    ‖TriGauss.normal P Y X‖ = TriGauss.normal P Y X := Real.norm_of_nonneg hnormalNonneg
    _ = C₀ * Real.exp (-(vdot (X-Y) (P⁻¹ *ᵥ (X-Y)))/2) := by rfl
    _ ≤ C₀ * Real.exp (-(c/4)*r2 X + c*r2 Y/2) :=
      mul_le_mul_of_nonneg_left hexp hC₀.le
    _ = amp * Real.exp (-(c/4)*r2 X) := by
      dsimp [amp, C₀]
      rw [Real.exp_add]
      ring

end TriBayes
end
end Landau.Sharp
