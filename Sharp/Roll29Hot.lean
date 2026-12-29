module
public import Sharp.Roll29Sample
public import Sharp.Lift29HotCenter
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Roll
variable {d : ℕ}

open Flex (Mat)
open scoped Matrix
variable {A B Q : Mat d} {Y u z : Space d} {i j k : Fin d} {s t : ℝ}
open Landau.Sharp.Dual Dual.SplitHeat Landau.Dynamics Landau.Angular
open scoped BigOperators
open Seed
open March (Readout)
variable {n : ℕ} {f : Space d → ℝ} {x : Space d}
open Coins

def hot (k : Fin d) (w : Cube (Fin d)) := blade (e k) (unit k w)

theorem hot_first (k : Fin d) (U : Readout d) (hf : Poly n f) :
    (𝔼 w, U.eval (gen (hot k w) 0 f)) = 0 := by
  simp only [hot,gen_eval k U _ hf]
  exact sample_centered k (fun i => U.eval (rot i k f))

theorem hot_second (hd : 2 ≤ d) (k : Fin d) (U : Readout d) (hf : Poly n f) :
    (𝔼 w, U.eval (gen (hot k w) 0 (gen (hot k w) 0 f))) =
      1/order d * ∑ i, U.eval (rot i k (rot i k f)) := by
  simp only [hot,gen_eval₂ k U _ hf]
  rw [Finset.expect_sum_comm,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show (𝔼 w, unit k w i * ∑ j, unit k w j * U.eval (rot i k (rot j k f))) =
      1/order d * (if i=k then 0 else U.eval (rot i k (rot i k f)))
    from sample_row hd k i (fun j => U.eval (rot i k (rot j k f)))]
  by_cases hi : i=k
  · subst i
    have he : rot k k (rot k k f) = fun _ => 0 := by funext v; simp [rot]
    rw [he,U.zero,ite_eq_left rfl]
  rw [ite_eq_right hi]

theorem hot_signal (hd : 2 ≤ d) (k : Fin d) (x : Space d) (U : Readout d)
    (hf : Poly n f) :
    2*(𝔼 w, sample k x w*U.eval (gen (hot k w) 0 f)) =
      4/order d * U.eval (Hot.twist k (Hot.arm k x) f) := by
  simp only [hot,gen_eval k U _ hf]
  change 2*(𝔼 w, sample k x w * sample k (fun i => U.eval (rot i k f)) w) = _
  rw [sample_cross hd,← gen_blade,gen_eval k U _ hf,← mul_assoc,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i=k
  · simp only [hi,ite_true,Hot.arm_zero,mul_zero,zero_mul]
  simp only [ite_eq_right hi,Hot.arm,Pi.smul_apply,smul_eq_mul]
  have he : Shift.off k x i = x i := by simp [Shift.off,e,Ne.symm hi]
  rw [he]
  ring

theorem hot_variance (hd : 2 ≤ d) (k : Fin d) (x : Space d) :
    (𝔼 w, sample k x w^2) = Hot.transverse k x := by
  simp only [sq]
  rw [sample_cross hd,Hot.transverse,r2,one_div,div_eq_inv_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i=k
  · simp [hi,Shift.off_axis]
  simp [hi,Shift.off,e,Ne.symm hi,sq]

#print axioms hot_second
#print axioms hot_signal
#print axioms hot_variance

end Roll
end
end Landau.Sharp
