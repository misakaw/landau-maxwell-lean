module
public import Sharp.TangentStrictOrder28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Shift

open Landau.Dynamics Landau.Velocity.Atom


variable {H G A : ℝ → ℝ} {B ε R u v : ℝ}

/-- H uses the kinetic sign, namely the integral of the density times
its logarithm. The direction of the displacement is fixed. -/
structure Control (H G A : ℝ → ℝ) (B : ℝ) : Prop where
  growth : ∀ z, HasDerivAt H (G z) z
  velocity : ∀ z, HasDerivAt G (A z) z
  flat : G 0 = 0
  speed : ∀ z, 0 ≤ z → |G z| ≤ B
  bend : ∀ z, 0 ≤ z → |A z| ≤ B
  change : ∀ z, 0 ≤ z → |A z - A 0| ≤ B*z

theorem secant {F D : ℝ → ℝ} (h : ∀ z, HasDerivAt F (D z) z) (hu : u < v) :
    ∃ s ∈ Ioo u v, D s * (v-u) = F v - F u := by
  obtain ⟨w,hw,he⟩ := exists_hasDerivAt_eq_slope F D hu
    (fun z _ => (h z).continuousAt.continuousWithinAt) (fun z _ => h z)
  exact ⟨w,hw,(eq_div_iff (sub_pos.mpr hu).ne').mp he⟩

theorem Control.small (hc : Control H G A B) (hB : 0 < B) (hr : 0 < r)
    (hu : r ≤ u) (he : ε*r < G r) :
    (ε-2*B*u)*u ≤ G u := by
  have hp := hr.trans_le hu
  obtain ⟨z,hz,heq⟩ := secant hc.velocity hr
  rw [hc.flat,sub_zero,sub_zero] at heq
  have h₁ := (lt_of_mul_lt_mul_right (he.trans_eq heq.symm) hr.le)
  obtain ⟨w,hw,hwe⟩ := secant hc.velocity hp
  rw [hc.flat,sub_zero,sub_zero] at hwe
  rw [← hwe]
  apply mul_le_mul_of_nonneg_right _ hp.le
  have h₂ := (abs_le.mp (hc.change z hz.1.le)).2
  have h₃ := (abs_le.mp (hc.change w hw.1.le)).1
  linarith only [h₁,h₂,h₃,mul_le_mul_of_nonneg_left (hz.2.le.trans hu) hB.le,
    mul_le_mul_of_nonneg_left hw.2.le hB.le]

theorem Control.forward (hc : Control H G A B) (hB : 0 < B)
    (hu : 0 ≤ u) (hh : 0 < h) :
    (G u-B*h)*h ≤ H (u+h)-H u := by
  obtain ⟨w,hw,he⟩ := secant hc.growth (lt_add_of_pos_right u hh)
  rw [add_sub_cancel_left] at he
  rw [← he]
  refine mul_le_mul_of_nonneg_right ?_ hh.le
  obtain ⟨z,hz,heq⟩ := secant hc.velocity hw.1
  have hz' := (abs_le.mp (hc.bend z (hu.trans hz.1.le))).1
  have h₁ := mul_le_mul_of_nonneg_right hz' (sub_nonneg.mpr hw.1.le)
  have h₂ := mul_le_mul_of_nonneg_left (show w-u ≤ h by linarith [hw.2]) hB.le
  linarith only [h₁,h₂,heq]

/-- A bad positive slope anywhere, even arbitrarily near zero, forces
a fixed entropy increase starting a positive distance from zero. -/
theorem Control.detect (hc : Control H G A B) (hB : 0 < B)
    (hε : 0 < ε) (hu : 0 < u) (hu' : 4*B*u ≤ ε)
    (hh : 0 < h) (hh' : 4*B*h ≤ ε*u) (hr : 0 ≤ r) (he : ε*r < G r) :
    ∃ z ∈ Icc u (max u (B/ε)), (ε*u/4)*h ≤ H (z+h)-H z := by
  have hr' : 0 < r := hr.lt_of_ne (by rintro rfl; simp [hc.flat] at he)
  have hrmax : r ≤ B/ε := by
    rw [le_div_iff₀ hε,mul_comm]
    exact he.le.trans (abs_le.mp (hc.speed r hr)).2
  let z := max u r
  have hz : u ≤ z := le_max_left _ _
  have hG : ε*u/2 ≤ G z := by
    rcases le_total r u with h₁|h₁
    · rw [show z = u by exact max_eq_left h₁]
      refine le_trans ?_ (hc.small hB hr' h₁ he)
      linarith only [mul_le_mul_of_nonneg_right hu' hu.le]
    rw [show z = r by exact max_eq_right h₁]
    linarith only [he,mul_le_mul_of_nonneg_left h₁ hε.le,mul_pos hε hu]
  exact ⟨z,⟨hz,max_le_max le_rfl hrmax⟩,
    (mul_le_mul_of_nonneg_right (by linarith only [hG,hh'] : ε*u/4 ≤ G z-B*h) hh.le).trans
      (hc.forward hB (hu.le.trans hz) hh)⟩

#print axioms Control.detect

end Shift

end
end Landau.Sharp
