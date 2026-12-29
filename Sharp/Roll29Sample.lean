module
public import Sharp.Roll29Generator
public import Sharp.Coins29Path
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

def unit (k : Fin d) (w : Cube (Fin d)) : Space d :=
  fun i => if i=k then 0 else bit w i/Real.sqrt (order d)

def sample (k : Fin d) (x : Space d) (w : Cube (Fin d)) :=
  ∑ i, unit k w i*x i

theorem unit_length (hd : 2 ≤ d) (k : Fin d) (w : Cube (Fin d)) :
    unit k w ⬝ᵥ unit k w = 1 := by
  have hq := order_pos hd
  have he (i : Fin d) : unit k w i * unit k w i =
      1/order d - (if i=k then 1/order d else 0) := by
    by_cases h : i=k
    · simp [unit,h]
    rw [← sq,unit,ite_eq_right h,div_pow,bit_sq,Real.sq_sqrt hq.le,ite_eq_right h,sub_zero]
  simp only [dotProduct,he,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  unfold order at hq ⊢
  field_simp

theorem hot_simple (hd : 2 ≤ d) (k : Fin d) (w : Cube (Fin d)) :
    Simple (blade (e k) (unit k w)) :=
  axis_blade k (unit_length hd k w) (by simp [unit])

def masked (k : Fin d) (x : Space d) : Space d :=
  fun i => if i=k then 0 else x i/Real.sqrt (order d)

theorem sample_draw (k : Fin d) (x : Space d) (w : Cube (Fin d)) :
    sample k x w = draw Finset.univ (masked k x) w := by
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i=k
  · simp [masked,unit,hi]
  simp only [masked,unit,ite_eq_right hi]
  ring

theorem sample_centered (k : Fin d) (x : Space d) :
    (𝔼 w, sample k x w) = 0 := by
  simp only [sample_draw]
  exact centered _ _

theorem sample_cross (hd : 2 ≤ d) (k : Fin d) (x y : Space d) :
    (𝔼 w, sample k x w*sample k y w) =
      1/order d * ∑ i, if i=k then 0 else x i*y i := by
  simp only [sample_draw]
  rw [Coins.cross,Finset.mul_sum]
  have hq := order_pos hd
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i=k
  · simp [hi,masked]
  rw [masked,masked,ite_eq_right hi,ite_eq_right hi,ite_eq_right hi,div_mul_div_comm,
    ← sq,Real.sq_sqrt hq.le]
  ring

theorem sample_row (hd : 2 ≤ d) (k i : Fin d) (z : Space d) :
    (𝔼 w, unit k w i * sample k z w) =
      1/order d * (if i=k then 0 else z i) := by
  have he (w : Cube (Fin d)) : unit k w i = sample k (e i) w := by
    simp [sample,e]
  simp only [he]
  rw [sample_cross hd]
  congr 1
  rw [Finset.sum_eq_single i]
  · simp [e]
  · intro b _ hb
    simp [e,Ne.symm hb]
  · simp

#print axioms sample_row
#print axioms hot_simple

end Roll
end
end Landau.Sharp
