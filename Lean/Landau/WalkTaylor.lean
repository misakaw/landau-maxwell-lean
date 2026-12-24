module

public import Landau.WalkSystem

@[expose] public section

/-! A second-order formula for the symmetric step, using only the one-dimensional
mean value theorem twice. The spatial directions are frozen during each step. -/

namespace Landau.Velocity.Walk
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000


theorem even_taylor {f g h : ℝ → ℝ} (hf : ∀ z, HasDerivAt f (g z) z)
    (hg : ∀ z, HasDerivAt g (h z) z) (hz : g 0 = 0) {r : ℝ} (hr : 0 < r) :
    ∃ u ∈ Ioo 0 r, f r - f 0 = r^2 * (h u / 2) := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun z => (hf z).continuousAt
  have hc' : Continuous g := continuous_iff_continuousAt.mpr fun z => (hg z).continuousAt
  have hsq (z : ℝ) : HasDerivAt (fun y => y*y) (2*z) z :=
    ((hasDerivAt_id' z).fun_mul (hasDerivAt_id' z)).congr_deriv (by ring)
  obtain ⟨s,hs,he⟩ := exists_ratio_hasDerivAt_eq_ratio_slope f g hr hc.continuousOn
    (fun z _ => hf z) (fun y => y*y) (fun z => 2*z) (by fun_prop) (fun z _ => hsq z)
  obtain ⟨u,hu,hg'⟩ := exists_hasDerivAt_eq_slope g h hs.1 hc'.continuousOn (fun z _ => hg z)
  refine ⟨u,⟨hu.1,hu.2.trans hs.2⟩,?_⟩
  rw [hz,sub_zero,sub_zero] at hg'
  rw [zero_mul,sub_zero,← (eq_div_iff hs.1.ne').mp hg'] at he
  apply mul_right_cancel₀ (show s ≠ 0 from hs.1.ne')
  linarith only [he]

variable {d : ℕ} {φ : Space d → ℝ} (x b v : Space d)

def arc (x b v : Space d) (z : ℝ) := x + z^2 • b + z • v
def tangent (b v : Space d) (z : ℝ) := (2*z) • b + v
def along (φ : Space d → ℝ) (x u : Space d) := ∑ i, u i * D i φ x
def slopeArc (φ : Space d → ℝ) (x b v : Space d) (z : ℝ) :=
  along φ (arc x b v z) (tangent b v z)

def secondArc (φ : Space d → ℝ) (x b v : Space d) (z : ℝ) :=
  ∑ i, (2*b i * D i φ (arc x b v z) +
    tangent b v z i * along (D i φ) (arc x b v z) (tangent b v z))

def localAction (φ : Space d → ℝ) (x b v : Space d) (z : ℝ) :=
  (secondArc φ x b v z + secondArc φ x b (-v) z)/2/2

theorem arc_deriv (z : ℝ) : HasDerivAt (arc x b v) (tangent b v z) z := by
  have hs : HasDerivAt (fun y => y^2) (2*z) z := by
    simp only [sq]
    exact ((hasDerivAt_id' z).fun_mul (hasDerivAt_id' z)).congr_deriv (by ring)
  exact ((hs.smul_const b).const_add x).fun_add (((hasDerivAt_id' z).smul_const v).congr_deriv (one_smul ℝ v))

theorem along_deriv (hφ : ContDiff ℝ ∞ φ) (z : ℝ) :
    HasDerivAt (fun u => φ (arc x b v u)) (slopeArc φ x b v z) z := by
  have hh := (hφ.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt z
    (arc_deriv x b v z)
  rw [fderiv_apply_sum] at hh
  exact hh

theorem tangent_deriv (i : Fin d) (z : ℝ) :
    HasDerivAt (fun u => tangent b v u i) (2*b i) z := by
  have hd := ((((hasDerivAt_id' z).const_mul 2).mul_const (b i)).add_const (v i))
  rw [mul_one] at hd
  exact hd

theorem second_deriv (hφ : ContDiff ℝ ∞ φ) (z : ℝ) :
    HasDerivAt (slopeArc φ x b v) (secondArc φ x b v z) z := by
  exact HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    (tangent_deriv b v i z).fun_mul (along_deriv x b v (smooth_D i hφ) z)

theorem move_taylor (hφ : ContDiff ℝ ∞ φ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ u ∈ Ioo 0 (Real.sqrt δ),
    (φ (move δ x b v true) + φ (move δ x b v false))/2 - φ x =
      δ * localAction φ x b v u := by
  have hz : (slopeArc φ x b v 0 + slopeArc φ x b (-v) 0)/2 = 0 := by
    simp [slopeArc,along,arc,tangent,Finset.sum_neg_distrib]
  obtain ⟨u,hu,he⟩ := even_taylor
    (f := fun z => (φ (arc x b v z) + φ (arc x b (-v) z))/2)
    (g := fun z => (slopeArc φ x b v z + slopeArc φ x b (-v) z)/2)
    (h := fun z => (secondArc φ x b v z + secondArc φ x b (-v) z)/2)
    (fun z => ((along_deriv x b v hφ z).fun_add (along_deriv x b (-v) hφ z)).div_const 2)
    (fun z => ((second_deriv x b v hφ z).fun_add (second_deriv x b (-v) hφ z)).div_const 2)
    hz (Real.sqrt_pos.mpr hδ)
  refine ⟨u,hu,?_⟩
  simpa [arc,move,Real.sq_sqrt hδ.le,localAction,sub_eq_add_neg,add_self_div_two] using he

theorem action_zero (φ : Space d → ℝ) :
    localAction φ x b v 0 = along φ x b + (∑ i, v i * along (D i φ) x v) / 2 := by
  have he (i : Fin d) : along (D i φ) x (-v) = -along (D i φ) x v := by
    simp [along,Finset.sum_neg_distrib]
  simp only [localAction,secondArc,arc,tangent,zero_pow (by decide : 2 ≠ 0),zero_smul,
    add_zero,mul_zero,zero_add,he,Pi.neg_apply,neg_mul_neg,Finset.sum_add_distrib]
  have hf : (∑ i, 2*b i * D i φ x) = 2*along φ x b := by
    simp only [along,Finset.mul_sum,mul_assoc]
  rw [hf]
  ring

end
end Landau.Velocity.Walk
