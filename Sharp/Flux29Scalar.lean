module
public import Sharp.Stage29Step
public import Sharp.ClockCeiling
public import Sharp.ChordCold
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Flux
variable {d : ℕ}

open Landau.Sharp.Dual Dual.SplitHeat Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open Landau.Velocity.Walk
open March (Readout Grid)
open Stage Roll
open Chord (driftWidth)
variable {μ : Measure (Space d)} {T r t h s m : ℝ}
  {x z : Space d} {k : Fin d} {i n : ℕ} {f : Space d → ℝ}

theorem gap (hh : 0 < h) :
    scale h ≤ 2*h ∧ 2*h - scale h ≤ 4*h^2 := by
  have hu : scale h ≤ 2*h := by
    unfold scale
    linarith only [Real.add_one_le_exp (-2*h)]
  refine ⟨hu,?_⟩
  have he := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (2*h))
    (Real.exp_pos (-2*h)).le
  rw [← Real.exp_add,show 2*h + -2*h = 0 by ring,Real.exp_zero] at he
  have ht := mul_le_mul_of_nonneg_left hu hh.le
  unfold scale at ht ⊢
  linarith only [he,ht]

theorem base_pos (hd : 2 ≤ d) (hh : 0 < h) : 0 < fisherClock d h :=
  (sq_pos_of_pos (scale_range hh).1).trans_le (fisherClock_lower hd hh.le)

theorem small (hd : 2 ≤ d) (hh : 0 < h) : fisherClock d h ≤ 8*h^2 := by
  have ho := order_pos hd
  have hr : (d:ℝ)/order d ≤ 2 := by
    rw [div_le_iff₀ ho,order]
    linarith only [show (2:ℝ) ≤ d by exact_mod_cast hd]
  exact (clock_ceiling hd hh.le).trans
    ((mul_le_mul hr (pow_le_pow_left₀ (scale_range hh).1.le (gap hh).1 2)
      (sq_nonneg _) zero_le_two).trans_eq (by ring))

/-- Exact heat for a step of length h with input diagonal m at
its left endpoint. The covariance increment is 2 h times this value. -/
def part (d : ℕ) (h m : ℝ) :=
  (fisherClock d h + m*driftWidth d h)/(2*h)

theorem part_eq (d : ℕ) (hh : 0 < h) (m : ℝ) :
    2*h*part d h m = scale h + (m-1)*driftWidth d h := by
  rw [part,mul_div_cancel₀ _ (by positivity)]
  unfold Chord.driftWidth
  ring

theorem part_pos (hd : 2 ≤ d) (hh : 0 < h) (hm : 0 ≤ m) : 0 < part d h m :=
  div_pos (add_pos_of_pos_of_nonneg (base_pos hd hh)
    (mul_nonneg hm (Chord.drift_pos hd hh).le)) (by positivity)

theorem part_upper (hd : 2 ≤ d) (hh : 0 < h) (hm : m ≤ d) : part d h m ≤ (d:ℝ)+1 := by
  have hf := (base_pos hd hh).le
  have hx := (Chord.drift_pos hd hh).le
  have hm' := mul_le_mul_of_nonneg_right hm hx
  have ht := mul_le_mul_of_nonneg_left (gap hh).1 (Nat.cast_nonneg (α:=ℝ) d)
  have hn := mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) hf
  rw [part,div_le_iff₀ (by positivity)]
  unfold Chord.driftWidth at hx hm' ⊢
  linarith only [ht,hn,hx,hm',(gap hh).1]

theorem part_error (hd : 2 ≤ d) (hh : 0 < h) (hm : m ∈ Icc (0:ℝ) d) :
    |part d h m - m| ≤ (6*(d:ℝ)+4)*h := by
  have ha := (gap hh).1
  have hb := (gap hh).2
  have hf := small hd hh
  have hu := (base_pos hd hh).le
  have h₁ := mul_le_mul hm.2 hb (sub_nonneg.mpr ha) (Nat.cast_nonneg _)
  have h₂ := mul_le_mul hm.2 hf hu (Nat.cast_nonneg _)
  have h₃ := mul_nonneg hm.1 (sub_nonneg.mpr ha)
  have h₄ := mul_nonneg hm.1 hu
  have hn := mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) (sq_nonneg h)
  have hp := part_eq d hh m
  unfold Chord.driftWidth at hp
  rw [abs_le]
  constructor <;> apply le_of_mul_le_mul_left _ (show 0 < 2*h by positivity) <;>
    linarith only [h₁,h₂,h₃,h₄,hn,hp,hf,hu,sq_nonneg h]

#print axioms part_eq
#print axioms part_error

end Flux
end
end Landau.Sharp
