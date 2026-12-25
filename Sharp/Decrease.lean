module
public import Sharp.OffsetBound
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval
open Landau.Dynamics
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000


variable {d : ℕ} {ν : Curve d} {t a b : ℝ}

variable {δ A B : ℝ}


def decrease (d : ℕ) := 5/(6+4*offsetRoot d/(d:ℝ))

theorem decrease_pos (hd : 2 ≤ d) : 0 < decrease d := by
  have hk := offsetRoot_pos hd
  unfold decrease
  positivity

theorem decrease_eq (hd : 2 ≤ d) :
    (3+2*offsetRoot d/(d:ℝ))*decrease d = 5/2 := by
  have hp : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hk := offsetRoot_pos hd
  unfold decrease
  field_simp
  ring

theorem dip_scalar (hd : 2 ≤ d) {Y Z s : ℝ}
    (h : Z + (Y - (d:ℝ))^2/(d:ℝ) - (d:ℝ) ≤ 3 + 1/(2*order d) - 5/2*s)
    (hy : (d:ℝ)+offsetRoot d - decrease d*s < Y) :
    Z ≤ (d:ℝ)+offsetRoot d-3*decrease d*s := by
  have hk := offsetRoot_pos hd
  have hp : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have he := congrArg (fun a : ℝ => a*s) (decrease_eq hd)
  have hh : offsetRoot d^2 - 2*offsetRoot d*decrease d*s ≤ (Y - (d:ℝ))^2 := by
    linarith only [sq_nonneg (Y - (d:ℝ) - offsetRoot d),
      mul_le_mul_of_nonneg_left hy.le hk.le]
  have hm := div_le_div_of_nonneg_right hh hp.le
  rw [← offsetRoot_eq hd] at h
  field_simp at hm he h
  apply le_of_mul_le_mul_left _ hp
  linarith only [hm,he,h]

#print axioms decrease_eq
#print axioms dip_scalar

end
end Landau.Sharp
