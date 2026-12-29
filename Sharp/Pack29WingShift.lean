module
public import Sharp.Pack29BandEval
@[expose] public section
namespace Landau.Sharp.Digits.Vector
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

namespace CoreWing

open Expr

def width (y w : ℝ) := (1+7*w-10*y*(1-w))/8

def focus : Expr → Expr
  | .X => X
  | .Y => Y
  | .Z => Z
  | .W => (1+7*W-10*Y*(1-W))/8
  | .val n => .val n
  | .add e f => .add (focus e) (focus f)
  | .mul e f => .mul (focus e) (focus f)
  | .pow e n => .pow (focus e) n
  | .neg e => .neg (focus e)
  | .frac e n => .frac (focus e) n

theorem focused (x y j w : ℝ) (e : Expr) :
    eval x y j w (focus e) = eval x y j (width y w) e := by
  induction e with
  | W =>
    rw [focus,eval_W]
    norm_num only [width,eval_frac,eval_add,eval_mul,eval_sub,eval_W,eval_Y,
      CoreBand.val1,CoreBand.val7,CoreBand.val10]
  | _ => simp_all only [focus,eval]

open Set

theorem reach {y w : ℝ} (hy : y ∈ Icc (0:ℝ) (1/10)) (hw : w ∈ Icc (0:ℝ) 1)
    (ha : 1 ≤ 8*w+10*y) :
    ∃ z ∈ Icc (0:ℝ) 1, width y z = w := by
  have h : 0 < 7+10*y := by linarith only [hy.1]
  refine ⟨(8*w+10*y-1)/(7+10*y),
    ⟨div_nonneg (sub_nonneg.mpr ha) h.le,
    (div_le_one h).mpr (by linarith only [hw.2])⟩,?_⟩
  unfold width
  field_simp
  ring

#print axioms focused
#print axioms reach
end CoreWing

end
end Landau.Sharp.Digits.Vector
