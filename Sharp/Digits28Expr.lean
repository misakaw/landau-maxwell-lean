module
public import Sharp.Digits28Form
@[expose] public section
namespace Landau.Sharp.Digits
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

inductive Term where
  | X
  | Y
  | val (n : ℕ)
  | neg (f : Term)
  | add (f g : Term)
  | mul (f g : Term)
  | pow (f : Term) (m : ℕ)
  | frac (f : Term) (m : ℕ)

namespace Term

instance : Add Term := ⟨Term.add⟩
instance : Mul Term := ⟨Term.mul⟩
instance : Neg Term := ⟨Term.neg⟩
instance : Sub Term := ⟨fun f g => f.add g.neg⟩
instance : Pow Term ℕ := ⟨Term.pow⟩
instance (n : ℕ) : OfNat Term n := ⟨Term.val n⟩
instance : HDiv Term ℕ Term := ⟨Term.frac⟩

def eval (x y : ℝ) : Term → ℝ
  | .X => x
  | .Y => y
  | .val n => n
  | .neg f => -eval x y f
  | .add f g => eval x y f + eval x y g
  | .mul f g => eval x y f * eval x y g
  | .pow f m => eval x y f ^ m
  | .frac f m => eval x y f / m

@[simp] theorem eval_val (x y : ℝ) (n : ℕ) :
    eval x y (OfNat.ofNat n) = (n:ℝ) := rfl
@[simp] theorem eval_add (x y : ℝ) (f g : Term) :
    eval x y (f+g) = eval x y f + eval x y g := rfl
@[simp] theorem eval_mul (x y : ℝ) (f g : Term) :
    eval x y (f*g) = eval x y f * eval x y g := rfl
@[simp] theorem eval_neg (x y : ℝ) (f : Term) :
    eval x y (-f) = -eval x y f := rfl
@[simp] theorem eval_sub (x y : ℝ) (f g : Term) :
    eval x y (f-g) = eval x y f - eval x y g := by rw [sub_eq_add_neg];rfl
@[simp] theorem eval_pow (x y : ℝ) (f : Term) (n : ℕ) :
    eval x y (f^n) = eval x y f ^ n := rfl
@[simp] theorem eval_frac (x y : ℝ) (f : Term) (n : ℕ) :
    eval x y (f/n) = eval x y f / n := rfl
@[simp] theorem eval_X (x y : ℝ) : eval x y X = x := rfl
@[simp] theorem eval_Y (x y : ℝ) : eval x y Y = y := rfl

def compile (c : Config) (A B : Form) : Term → Form
  | .X => A
  | .Y => B
  | .val n => Form.num n
  | .neg f => (compile c A B f).flip
  | .add f g => Form.add c (compile c A B f) (compile c A B g)
  | .mul f g => (compile c A B f).mul (compile c A B g)
  | .pow f m => (compile c A B f).pow m
  | .frac f m => if m = 0 then Form.num 0 else (compile c A B f).div m

theorem sound {c : Config} {x y a b : ℝ} {A B : Form}
    (ha : Form.Fits c x y A a) (hb : Form.Fits c x y B b) (f : Term) :
    Form.Fits c x y (compile c A B f) (eval a b f) := by
  induction f with
  | X => exact ha
  | Y => exact hb
  | val n => exact Form.fits_num c x y n
  | neg f h => exact h.flip
  | add f g h k => exact h.add k
  | mul f g h k => exact h.mul k
  | pow f m h => exact h.pow m
  | frac f m h =>
    cases m with
    | zero => simpa [eval,compile] using Form.fits_num c x y 0
    | succ m => exact h.div (Nat.succ_pos m)

end Term

#print axioms Term.sound

end
end Landau.Sharp.Digits
