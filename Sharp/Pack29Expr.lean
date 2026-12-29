module
public import Sharp.Pack29Align
@[expose] public section
namespace Landau.Sharp.Digits.Vector
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

inductive Expr where
  | X
  | Y
  | Z
  | W
  | val (n : ℕ)
  | neg (f : Expr)
  | add (f g : Expr)
  | mul (f g : Expr)
  | pow (f : Expr) (m : ℕ)
  | frac (f : Expr) (m : ℕ)

namespace Expr

instance : Add Expr := ⟨Expr.add⟩
instance : Mul Expr := ⟨Expr.mul⟩
instance : Neg Expr := ⟨Expr.neg⟩
instance : Sub Expr := ⟨fun f g => f.add g.neg⟩
instance : Pow Expr ℕ := ⟨Expr.pow⟩
instance (n : ℕ) : OfNat Expr n := ⟨Expr.val n⟩
instance : HDiv Expr ℕ Expr := ⟨Expr.frac⟩

def eval (x y z w : ℝ) : Expr → ℝ
  | .X => x
  | .Y => y
  | .Z => z
  | .W => w
  | .val n => n
  | .neg f => -eval x y z w f
  | .add f g => eval x y z w f + eval x y z w g
  | .mul f g => eval x y z w f * eval x y z w g
  | .pow f m => eval x y z w f ^ m
  | .frac f m => eval x y z w f / m

@[simp] theorem eval_val (x y z w : ℝ) (n : ℕ) :
    eval x y z w (OfNat.ofNat n) = (n:ℝ) := rfl
@[simp] theorem eval_add (x y z w : ℝ) (f g : Expr) :
    eval x y z w (f+g) = eval x y z w f + eval x y z w g := rfl
@[simp] theorem eval_mul (x y z w : ℝ) (f g : Expr) :
    eval x y z w (f*g) = eval x y z w f * eval x y z w g := rfl
@[simp] theorem eval_neg (x y z w : ℝ) (f : Expr) :
    eval x y z w (-f) = -eval x y z w f := rfl
@[simp] theorem eval_sub (x y z w : ℝ) (f g : Expr) :
    eval x y z w (f-g) = eval x y z w f - eval x y z w g := by rw [sub_eq_add_neg];rfl
@[simp] theorem eval_pow (x y z w : ℝ) (f : Expr) (n : ℕ) :
    eval x y z w (f^n) = eval x y z w f ^ n := rfl
@[simp] theorem eval_frac (x y z w : ℝ) (f : Expr) (n : ℕ) :
    eval x y z w (f/n) = eval x y z w f / n := rfl
@[simp] theorem eval_X (x y z w : ℝ) : eval x y z w X = x := rfl
@[simp] theorem eval_Y (x y z w : ℝ) : eval x y z w Y = y := rfl

@[simp] theorem eval_Z (x y z w : ℝ) : eval x y z w Z = z := rfl
@[simp] theorem eval_W (x y z w : ℝ) : eval x y z w W = w := rfl

def compile (c : Radix) (A B C D : Ratio) : Expr → Ratio
  | .X => A
  | .Y => B
  | .Z => C
  | .W => D
  | .val n => Ratio.num n
  | .neg f => (compile c A B C D f).flip
  | .add f g => Ratio.add c (compile c A B C D f) (compile c A B C D g)
  | .mul f g => (compile c A B C D f).mul (compile c A B C D g)
  | .pow f m => (compile c A B C D f).pow m
  | .frac f m => if m = 0 then Ratio.num 0 else (compile c A B C D f).div m

theorem sound {c : Radix} {u : Point} {a b r s : ℝ} {A B C D : Ratio}
    (ha : Ratio.Fits c u A a) (hb : Ratio.Fits c u B b)
    (hc : Ratio.Fits c u C r) (hd : Ratio.Fits c u D s) (f : Expr) :
    Ratio.Fits c u (compile c A B C D f) (eval a b r s f) := by
  induction f with
  | X => exact ha
  | Y => exact hb
  | Z => exact hc
  | W => exact hd
  | val n => exact Ratio.fits_num c u n
  | neg f h => exact h.flip
  | add f g h k => exact h.add k
  | mul f g h k => exact h.mul k
  | pow f m h => exact h.pow m
  | frac f m h =>
    cases m with
    | zero => simpa [eval,compile] using Ratio.fits_num c u 0
    | succ m => exact h.div (Nat.succ_pos m)

end Expr

#print axioms Expr.sound

end
end Landau.Sharp.Digits.Vector
