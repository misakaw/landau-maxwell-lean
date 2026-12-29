module
public import Sharp.TriEntropy28Decay
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped Matrix ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 4096

namespace TriEntropy
open TriBayes TriGauss AngleMix

variable {n : ℕ} {w : Fin n → ℝ}

variable {B : ℝ} {Q : TriGauss.Mat} {Y : Point3}

theorem normal_uniform (hB : 1 ≤ B) : ∃ A a : ℝ, 0 ≤ A ∧ 0 < a ∧
    ∀ (Q : TriGauss.Mat) (Y : Point3), Q.PosDef → MatCap B Q → MatCap B Q⁻¹ →
      VecCap B Y → ∀ X, |TriGauss.normal Q Y X| ≤ A*Real.exp (-a * r2 X) := by
  obtain ⟨d,hd,hdet⟩ := det_floor hB
  have hBp : 0 < B := by linarith
  let c := (3*B)⁻¹
  have hc : 0 < c := by unfold c;positivity
  let R := 3*B^2
  let G := gauss 1 (0:Point3)
  have hG : 0 < G := gauss_pos (x := (0 : Point3)) (by norm_num)
  refine ⟨(G / Real.sqrt d)*Real.exp (c*R/2),c/4,by positivity,by positivity,
    fun Q Y hQ hq hi hy X => ?_⟩
  have hY : r2 Y ≤ R := by
    have hh := Finset.sum_le_sum (s:=Finset.univ)
      fun j _ => sq_le_sq.mpr ((hy j).trans (le_abs_self B))
    norm_num [Finset.sum_const,nsmul_eq_mul] at hh
    exact hh
  have ht := Walk.r2_triangle (X-Y) Y
  rw [sub_add_cancel] at ht
  have hD : r2 X / 2 - R ≤ r2 (X-Y) := by linarith only [hY,ht]
  have hE := (mul_le_mul_of_nonneg_left hD hc.le).trans (entry_coercive hBp hQ hq (X-Y))
  have he : Real.exp (-(vdot (X-Y) (Q⁻¹ *ᵥ (X-Y))) / 2) ≤
      Real.exp (c*R/2 - c/4*r2 X) := by
    apply Real.exp_le_exp.mpr
    linarith only [hE]
  have hg : G / Real.sqrt Q.det ≤ G / Real.sqrt d :=
    div_le_div_of_nonneg_left hG.le (Real.sqrt_pos.mpr hd)
      (Real.sqrt_le_sqrt (hdet Q hQ hi))
  rw [abs_of_pos (TriGauss.normal_pos hQ Y X),mul_assoc,← Real.exp_add,
    show c*R/2 + -(c/4)*r2 X = c*R/2 - c/4*r2 X by ring]
  exact mul_le_mul hg he (Real.exp_nonneg _) (by positivity)

#print axioms normal_uniform

end TriEntropy
end
end Landau.Sharp
