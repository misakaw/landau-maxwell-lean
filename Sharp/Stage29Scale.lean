module
public import Sharp.Stage29Error
public import Sharp.Roll29Average
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Stage
variable {d : ℕ}

open Flex (Mat)
open scoped Matrix
variable {A B Q : Mat d} {Y u z : Space d} {i j k : Fin d} {s t : ℝ}
open Seed
open March (Readout)
open Landau.Sharp.Dual
variable {n : ℕ} {f : Space d → ℝ} {r c : ℝ}
open scoped BigOperators
open Roll
variable {h τ : ℝ} {x M : Space d}

def radius (r h : ℝ) : ℝ := r*Real.sqrt h

/-- At fixed label the finite alphabets and the temperature curve
can be bounded before choosing the number of time steps. -/
structure Limits (k : Fin d) (x : Space d) (r : ℝ) : Prop where
  one : 1 ≤ r
  entry : r2 x ≤ r
  cold : ∀ i j a b, |Roll.cold k i j a b| ≤ r+1
  hot : ∀ w i j, |Roll.hot k w i j| ≤ r+1
  factor : Real.sqrt ((d:ℝ)^2/order d) ≤ r
  pair : Real.sqrt 2 ≤ r
  sample : ∀ w, |Real.sqrt 2 * Roll.sample k x w| ≤ r

theorem limits (k : Fin d) (x : Space d) (u : ℝ) : ∃ r, u ≤ r ∧ Limits k x r := by
  obtain ⟨a,ha⟩ := (Set.finite_range (fun p : Pair d × Pair d =>
    |cold k p.1.1 p.1.2 p.2.1 p.2.2|)).bddAbove
  obtain ⟨b,hb⟩ := (Set.finite_range (fun p : Sign d × Pair d =>
    |hot k p.1 p.2.1 p.2.2|)).bddAbove
  obtain ⟨c,hc⟩ := (Set.finite_range (fun w => |Real.sqrt 2 * sample k x w|)).bddAbove
  let r := max u (max 1 (max (r2 x) (max a (max b
    (max (Real.sqrt ((d:ℝ)^2/order d)) (max (Real.sqrt 2) c))))))
  have hu : u ≤ r := by unfold r; exact le_max_left _ _
  have ha' : a ≤ r := by simp [r,le_max_iff]
  have hb' : b ≤ r := by simp [r,le_max_iff]
  have hc' : c ≤ r := by simp [r,le_max_iff]
  refine ⟨r,hu,?_,?_,?_,?_,?_,?_,?_⟩
  · simp [r,le_max_iff]
  · simp [r,le_max_iff]
  · exact fun i j s t => (ha (Set.mem_range_self ((i,j),(s,t)))).trans
      (ha'.trans (le_add_of_nonneg_right zero_le_one))
  · exact fun w i j => (hb (Set.mem_range_self (w,(i,j)))).trans
      (hb'.trans (le_add_of_nonneg_right zero_le_one))
  · simp [r,le_max_iff]
  · simp [r,le_max_iff]
  exact fun w => (hc (Set.mem_range_self w)).trans hc'

theorem Limits.short (hr : Limits k x r) (hh : h ∈ Icc (0:ℝ) 1) : h ≤ radius r h := by
  have hc := Real.sqrt_nonneg h
  have ha : h ≤ Real.sqrt h := (Real.le_sqrt hh.1 hh.1).mpr (by rw [sq]; exact mul_le_of_le_one_right hh.1 hh.2)
  exact ha.trans (le_mul_of_one_le_left hc hr.one)

theorem Limits.bounds (hr : Limits k x r) (hd : 2 ≤ d) (hh : h ∈ Icc (0:ℝ) 1) :
    Range (coldAngle d h) (hotAngle h) h (radius r h) := by
  have ho := order_pos hd
  have hs := Real.sqrt_nonneg h
  refine ⟨hh.1,⟨Real.sqrt_nonneg _,?_⟩,⟨Real.sqrt_nonneg _,?_⟩,hr.short hh,?_⟩
  · rw [coldAngle,Real.sqrt_mul (by positivity)]
    exact mul_le_mul_of_nonneg_right hr.factor hs
  · rw [hotAngle,Real.sqrt_mul (by norm_num)]
    exact mul_le_mul_of_nonneg_right hr.pair hs
  exact (Real.sq_sqrt hh.1).symm.trans_le
    (pow_le_pow_left₀ hs (le_mul_of_one_le_left hs hr.one) _)

theorem Limits.signal (hr : Limits k x r) (h : ℝ) (w : Sign d) :
    |stepSignal k x h w| ≤ radius r h := by
  rw [stepSignal,hotAngle,Real.sqrt_mul (by norm_num),mul_right_comm,
    abs_mul,abs_of_nonneg (Real.sqrt_nonneg h)]
  exact mul_le_mul_of_nonneg_right (hr.sample w) (Real.sqrt_nonneg _)

theorem radius_cube (r : ℝ) (hh : 0 ≤ h) :
    radius r h ^ 3 = r^3 * Real.sqrt h * h := by
  rw [radius,mul_pow,pow_succ (Real.sqrt h),Real.sq_sqrt hh]
  ring

#print axioms limits
#print axioms Limits.bounds
#print axioms Limits.signal

end Stage
end
end Landau.Sharp
