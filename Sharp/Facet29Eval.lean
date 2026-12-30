module
public import Sharp.Facet29Code
public import Sharp.Facet29Nominal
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

open Set

private theorem one (n : ℕ) : (Expr.val n).eval 0 j t v = n := rfl

@[simp] private theorem num1 : Expr.eval 0 j t v 1 = 1 := by
  rw [Expr.eval_val]
  norm_num

@[simp] private theorem num2 : Expr.eval 0 j t v 2 = 2 := by
  rw [Expr.eval_val]
  norm_num

@[simp] private theorem num5 : Expr.eval 0 j t v 5 = 5 := by
  rw [Expr.eval_val]
  norm_num

@[simp] private theorem num6 : Expr.eval 0 j t v 6 = 6 := by
  rw [Expr.eval_val]
  norm_num

@[simp] private theorem num8 : Expr.eval 0 j t v 8 = 8 := by
  rw [Expr.eval_val]
  norm_num

@[simp] private theorem num9 : Expr.eval 0 j t v 9 = 9 := by
  rw [Expr.eval_val]
  norm_num

theorem eq_range : rangeS.eval 0 j t v = t*(1-8*v) := by
  norm_num [rangeS]

theorem z_eval (h : s = t*(1-8*v)) : z.eval 0 j t v = pZ j s := by
  norm_num [z,pZ,eq_range,h]

theorem zd_eval (h : s = t*(1-8*v)) : zd.eval 0 j t v = pZd j s := by
  norm_num [zd,pZd,eq_range,h]

theorem c_eval (h : s = t*(1-8*v)) : c₀.eval 0 j t v = pC j s := by
  norm_num [c₀,pC,eq_range,h]

theorem cd_eval (h : s = t*(1-8*v)) : c₀d.eval 0 j t v = pCd j s := by
  norm_num [c₀d,pCd,eq_range,h]

theorem eval_int (k : ℤ) : (int k).eval 0 j t v = k := by
  rw [int,Expr.eval_sub,one,one]
  exact_mod_cast (by omega : (k.toNat:ℤ)-((-k).toNat:ℤ)=k)

theorem line_val (w : Window) (b : Bool) :
    (line b w).val j t v = ((side b w:ℝ)+(6*j-1)*w.slope)/600 := by
  norm_num [line,Pair.val,eval_int]

theorem tracks_line (hj : j ∈ Icc (0:ℝ) (1/3)) (w : Window) (b : Bool) (t v : ℝ) :
    Pair.Tracks j t v (line b w) (if b then w.center (6*j-1)+w.half
      else w.center (6*j-1)-w.half) := by
  have hx : |6*j-1| ≤ 1 := abs_le.mpr ⟨by linarith [hj.1],by linarith [hj.2]⟩
  have ha (s : ℤ) : (↑s.natAbs:ℝ) = |(s:ℝ)| := by
    rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
  constructor
  · rw [line_val]
    change _ ≤ (Quota.frac ((side b w).natAbs+w.slope.natAbs) 600).val
    rw [Quota.val_frac _ (by decide),Nat.cast_add,ha,ha,Nat.cast_ofNat,abs_div,
      abs_of_pos (by norm_num : (0:ℝ)<600)]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [abs_mul]
    exact mul_le_of_le_one_left (by positivity) hx
  rw [line_val]
  change _ ≤ (0:Quota).val
  rw [Quota.val_zero,abs_nonpos_iff,sub_eq_zero]
  cases b <;> simp [Window.center,Window.half,side] <;> ring

#print axioms tracks_line

end Facet
end
end Landau.Sharp
