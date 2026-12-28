module
public import Sharp.Digits28Margin
@[expose] public section
namespace Landau.Sharp.Digits
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Term

def plug (u v : Term) : Term → Term
  | X => u
  | Y => v
  | val n => val n
  | neg f => -(plug u v f)
  | add f g => plug u v f + plug u v g
  | mul f g => plug u v f * plug u v g
  | pow f m => (plug u v f)^m
  | frac f m => (plug u v f)/m

theorem eval_plug (x y : ℝ) (f u v : Term) :
    (plug u v f).eval x y = f.eval (u.eval x y) (v.eval x y) := by
  induction f <;> simp only [plug,eval,eval_neg,eval_add,eval_mul,eval_pow,eval_frac, *]

end Term

namespace D3
open Term

theorem plug_margin (x y : ℝ) (u v : Term) :
    (margin u v).eval x y = (margin X Y).eval (u.eval x y) (v.eval x y) :=
  eval_plug x y (margin X Y) u v

end D3

#print axioms D3.plug_margin

end
end Landau.Sharp.Digits
