module
public import Sharp.ChordWidths
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Center

open Landau.Dynamics Landau.Velocity.Atom

open Chord

def ratio (d : ℕ) (t : ℝ) := angularWidth d t / scale t
def normRate (d : ℕ) := (d:ℝ) / order d

theorem normRate_pos (hd : 2 ≤ d) : 0 < normRate d :=
  div_pos (Nat.cast_pos.mpr (by omega)) (order_pos hd)

theorem normRate_eq (hd : 2 ≤ d) : normRate d = 1 + 1 / order d := by
  have h := (order_pos hd).ne'
  unfold normRate
  unfold order at h ⊢
  field_simp
  ring

theorem ratio_range (hd : 2 ≤ d) (ht : 0 < t) :
    ratio d t ∈ Ico (0:ℝ) 1 := by
  have hs := (scale_range ht).1
  have ha := (angular_gap hd ht.le).1
  unfold driftWidth at ha
  refine ⟨div_nonneg (angular_nonneg hd ht.le) hs.le,(div_lt_iff₀ hs).mpr ?_⟩
  nlinarith only [fisherClock_lower hd ht.le,ha,hs]

theorem tangent_scale (ht : 0 ≤ t) : (1+t)*scale t ≤ 2*t := by
  let f (s : ℝ) := 2*s - (1+s)*scale s
  let g (s : ℝ) := 1 - (1+2*s)*Real.exp (-2*s)
  have hg : ∀ s, 0 ≤ s → 0 ≤ g s := by
    intro s _
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (2*s)) (Real.exp_pos (-2*s)).le
    rw [← Real.exp_add,show 2*s + -2*s = 0 by ring,Real.exp_zero] at h
    unfold g
    linarith only [h]
  have hf (s : ℝ) : HasDerivAt f (g s-0*f s) s := by
    apply (((hasDerivAt_id' s).const_mul 2).sub
      (((hasDerivAt_id' s).const_add 1).mul (scale_ode s))).congr_deriv
    simp only [zero_mul,sub_zero,g,scale]
    ring
  exact sub_nonneg.mp (positive_forcing (L := 0) (f := f) (g := g) ht
    (by simp [f,scale]) hf hg)

theorem growth (hd : 2 ≤ d) (ht : 0 < t) :
    (1+normRate d*t)*thermalFactor d t ≤ ratio d t := by
  have hq := order_pos hd
  have hs := (scale_range ht).1
  have ha : angularWidth d t = order d * (Real.exp (2*t/order d)-1)*thermalFactor d t := by
    have he : -damp d*t = 2*t/order d + -relaxationRate d*t := by
      unfold damp relaxationRate
      unfold order at hq ⊢
      field_simp
      ring
    rw [angularWidth,he,Real.exp_add,thermalFactor]
    ring
  rw [ratio,le_div_iff₀ hs,ha,mul_right_comm]
  apply mul_le_mul_of_nonneg_right _ (thermalFactor_pos _ _).le
  have ht' : scale t ≤ 2*t := by
    unfold scale
    linarith only [Real.add_one_le_exp (-2*t)]
  have hq' := Real.quadratic_le_exp_of_nonneg (show 0 ≤ 2*t/order d by positivity)
  have ha' := mul_le_mul_of_nonneg_left hq' hq.le
  have he : order d * (1 + 2*t/order d + (2*t/order d)^2 / 2) =
      order d + 2*t + 2*t^2/order d := by field_simp
  rw [he] at ha'
  have hb := mul_le_mul_of_nonneg_left ht' (show 0 ≤ t/order d by positivity)
  rw [normRate_eq hd]
  simp only [div_eq_mul_inv] at ha' hb ⊢
  linarith only [ha',hb,tangent_scale ht.le]

#print axioms growth

end Center

end
end Landau.Sharp
