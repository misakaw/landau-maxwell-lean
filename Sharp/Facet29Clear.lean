module
public import Sharp.Facet29Code
@[expose] public section
namespace Landau.Sharp
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Facet

open Crate (Quota)
open Digits.Vector (Expr)
open Quarry (Index Param)
open Market (Window box)
variable {j t v r s : ℝ}

open Digits.Vector (Radix nonneg verify Proper)
open Digits (Segment)
open Set

def sufficient (b : Bool) (i : Index) (c : Radix) : Bool :=
  (gap b i).err.le (Quota.frac (units i) 1000) &&
  verify c ⟨0,1,1⟩ ⟨0,1,3⟩ ⟨0,103,1000⟩ ⟨0,1,8⟩ (diff b i)

theorem enough {i : Index} {b : Bool} {c : Radix} (h : sufficient b i c)
    (hj : j ∈ Icc (0:ℝ) (1/3)) (ht : t ∈ Icc (0:ℝ) (103/1000))
    (hv : v ∈ Icc (0:ℝ) (1/8)) (hr : Pair.Tracks j t v (gap b i) r) :
    0 ≤ r := by
  obtain ⟨he,hc⟩ := Bool.and_eq_true_iff.mp h
  have hm : 0 ≤ (diff b i).eval 0 j t v := by
    refine nonneg ?_ ?_ ?_ ?_ hc ?_ ?_ ?_ ?_
    all_goals norm_num [Proper,Segment.lo,Segment.hi,Set.mem_Icc] at hj ht hv ⊢
    all_goals constructor <;> linarith
  have hh := Quota.of_le he
  rw [Quota.val_frac _ (by decide),Nat.cast_ofNat] at hh
  rw [diff,Expr.eval_sub,Expr.eval_frac] at hm
  change 0 ≤ (gap b i).val j t v - ↑(units i)/(↑(1000:ℕ):ℝ) at hm
  rw [Nat.cast_ofNat] at hm
  linarith only [hm,hh,(abs_le.mp hr.2).1]

#print axioms enough

end Facet
end
end Landau.Sharp
