module
public import Sharp.CenterCost28
public import Sharp.CenterAlgebra28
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

/-- The exact excess in the second-moment Fisher bound. -/
def excess (d : ℕ) (b t : ℝ) :=
  normRate d*(1-b)^2*ratio d t*(ratio d t-thermalFactor d t) /
    (Real.exp (-2*t)*(1-(1-b)*ratio d t)*(1+(1-b)/order d*ratio d t))

theorem excess_le [NeZero d] (hd : 2 ≤ d) (hb : b ∈ Icc (0:ℝ) 1) (ht : 0 < t) :
    (d:ℝ)+excess d b t ≤ Peak.value (point d b) t := by
  obtain ⟨hw,hv⟩ := conditions hd hb ht
  have h := fisher_lower hd hb ht
  rw [cost hd hb ht,scale_exp] at h
  have he := scalar (R := thermalFactor d t) (order_pos hd) (Real.exp_pos (-2*t))
    (scale_range ht).1 rfl hw hv
  rw [show order d+1 = (d:ℝ) by unfold order; ring,← normRate_eq hd] at he
  rw [excess,← he]
  exact h

/-- A lower envelope with an elementary short-time limit. -/
def incrementFloor (d : ℕ) (b t : ℝ) :=
  normRate d*(1-b)^2*(thermalFactor d t)^2/(3*normRate d+b/t)

theorem floor_le (hd : 2 ≤ d) (hb : b ∈ Icc (0:ℝ) 1) (ht : 0 < t) :
    incrementFloor d b t ≤ excess d b t := by
  have hq := order_pos hd
  have hn := normRate_pos hd
  have hR := thermalFactor_pos d t
  have h0 := hb.1
  have hx := sub_nonneg.mpr hb.2
  obtain ⟨hw,hv⟩ := conditions hd hb ht
  have hr := ratio_range hd ht
  have hl : thermalFactor d t ≤ ratio d t := by
    linarith only [ratio_lift hd ht,mul_pos (mul_pos hn ht) hR]
  have hw' : 1-(1-b)*ratio d t ≤ 3*normRate d*t+b := by
    nlinarith only [ratio_tangent hd ht,mul_le_mul_of_nonneg_left hr.2.le h0]
  have hv' : 1+(1-b)/order d*ratio d t ≤ normRate d := by
    rw [normRate_eq hd,add_le_add_iff_left]
    exact (mul_le_of_le_one_right (by positivity) hr.2.le).trans
      (div_le_div_of_nonneg_right (by linarith only [h0]) hq.le)
  have he : Real.exp (-2*t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have he' : Real.exp (-2*t)*(1-(1-b)*ratio d t)*(1+(1-b)/order d*ratio d t)
      ≤ (3*normRate d*t+b)*normRate d :=
    mul_le_mul ((mul_le_of_le_one_left hw.le he).trans hw') hv' hv.le (by positivity)
  let U := normRate d*(1-b)^2*thermalFactor d t*(normRate d*t*thermalFactor d t)
  have hU : 0 ≤ U := by unfold U; positivity
  calc
    incrementFloor d b t = U/((3*normRate d*t+b)*normRate d) := by
      unfold incrementFloor U
      have h : 0 < 3*normRate d*t+b := by positivity
      have h' : 0 < 3*normRate d+b/t := by positivity
      field_simp
    _ ≤ _ := by
      apply (div_le_div_of_nonneg_left hU (by positivity) he').trans
      exact div_le_div_of_nonneg_right (mul_le_mul
        (mul_le_mul_of_nonneg_left hl (by positivity)) (ratio_lift hd ht)
        (by positivity) (mul_nonneg (by positivity) hr.1)) (by positivity)

#print axioms excess_le
#print axioms floor_le

end Center

end
end Landau.Sharp
