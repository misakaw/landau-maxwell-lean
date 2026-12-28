module
public import Sharp.PlaneBudget28Bridge
public import Sharp.PlaneBudget28Box
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace PlaneAxis

/-- Horner evaluation on the unit square. All certificate entries
are integers. Negative tails are bounded by their lower endpoint
and nonnegative tails by zero. -/
def evalRow (x : ℝ) : List ℤ → ℝ
  | [] => 0
  | a :: q => a + x * evalRow x q

def lowRow : List ℤ → ℤ
  | [] => 0
  | a :: q => a + min 0 (lowRow q)

def evalRows (x y : ℝ) : List (List ℤ) → ℝ
  | [] => 0
  | c :: q => evalRow x c + y * evalRows x y q

def lowRows : List (List ℤ) → ℤ
  | [] => 0
  | c :: q => lowRow c + min 0 (lowRows q)

theorem tail_lower {x a : ℝ} {k : ℤ} (h : 0 ≤ x) (hu : x ≤ 1)
    (hk : (k:ℝ) ≤ a) : ((min 0 k : ℤ):ℝ) ≤ x*a := by
  have hl : (↑(min 0 k) : ℝ) ≤ 0 := by exact_mod_cast min_le_left (0:ℤ) k
  have ha : (↑(min 0 k) : ℝ) ≤ a :=
    le_trans (by exact_mod_cast min_le_right (0:ℤ) k) hk
  nlinarith only [mul_le_mul_of_nonneg_left ha h,
    mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hu) hl]

theorem row_lower {x : ℝ} (h : 0 ≤ x) (hu : x ≤ 1) (c : List ℤ) :
    (lowRow c : ℝ) ≤ evalRow x c := by
  induction c with
  | nil => simp [lowRow,evalRow]
  | cons a c ih =>
    rw [lowRow,evalRow,Int.cast_add]
    exact add_le_add_right (tail_lower h hu ih) _

theorem rows_lower {x y : ℝ} (h : 0 ≤ x) (hu : x ≤ 1) (h' : 0 ≤ y) (hu' : y ≤ 1)
    (c : List (List ℤ)) : (lowRows c : ℝ) ≤ evalRows x y c := by
  induction c with
  | nil => simp [lowRows,evalRows]
  | cons a c ih =>
    rw [lowRows,evalRows,Int.cast_add]
    exact add_le_add (row_lower h hu _) (tail_lower h' hu' ih)

theorem rows_pos {x y : ℝ} (h : 0 ≤ x) (hu : x ≤ 1/5) (h' : 1/2 ≤ y) (hu' : y ≤ 3/5)
    {c : List (List ℤ)} (hc : 0 < lowRows c) :
    0 < evalRows (10*y-5) (1-5*x) c := by
  apply lt_of_lt_of_le (Int.cast_pos.mpr hc)
  exact rows_lower (by linarith) (by linarith) (by linarith) (by linarith) c

#print axioms rows_pos

end PlaneAxis

end
end Landau.Sharp
