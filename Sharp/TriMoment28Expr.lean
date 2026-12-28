module
public import Sharp.TriMoment28Sparse
@[expose] public section
namespace Landau.Sharp.TriMoment
noncomputable section
open Digits.Uni
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

open Digits
namespace Sparse

inductive Expr
  | val : ℕ → Expr
  | clock : ℕ → Expr
  | atom : ℕ → Expr
  | add : Expr → Expr → Expr
  | sub : Expr → Expr → Expr
  | neg : Expr → Expr
  | mul : Expr → Expr → Expr

namespace Expr

instance (n : ℕ) : OfNat Expr n where ofNat := val n
instance : Add Expr where add := add
instance : Sub Expr where sub := sub
instance : Neg Expr where neg := neg
instance : Mul Expr where mul := mul

def eval (q : ℝ) (w : Vars) : Expr → ℝ
  | val n => n
  | clock n => q^n
  | atom i => w i
  | add A B => eval q w A + eval q w B
  | sub A B => eval q w A - eval q w B
  | neg A => -eval q w A
  | mul A B => eval q w A * eval q w B

def encodeAt (b : ℕ) : Expr → Poly
  | val n => [([],Signed.num n)]
  | clock n => [([],unit b n)]
  | atom i => [([i],Signed.num 1)]
  | add A B => plus (encodeAt b A) (encodeAt b B)
  | sub A B => plus (encodeAt b A) (flip (encodeAt b B))
  | neg A => flip (encodeAt b A)
  | mul A B => times (encodeAt b A) (encodeAt b B)

theorem fits (b : ℕ) (q : ℝ) (w : Vars) (A : Expr) :
    Fits b q w (encodeAt b A) (eval q w A) := by
  induction A with
  | val n =>
    simpa only [encodeAt,eval,mono,mul_one,add_zero] using
      (Fits.cons (i:=[]) (w:=w) (Signed.fits_num (cfg b) 1 q 0 n) Fits.nil)
  | clock n =>
    simpa only [encodeAt,eval,mono,mul_one,add_zero] using
      (Fits.cons (i:=[]) (w:=w) (fits_unit b n q) Fits.nil)
  | atom i =>
    simpa only [encodeAt,eval,mono,mul_one,add_zero,Nat.cast_one,one_mul] using
      (Fits.cons (i:=[i]) (w:=w) (Signed.fits_num (cfg b) 1 q 0 1) Fits.nil)
  | add _ _ ih ikh => exact ih.add_ok ikh
  | sub _ _ ih ikh => rw [eval,sub_eq_add_neg]; exact ih.add_ok ikh.flip_ok
  | neg _ ih => exact ih.flip_ok
  | mul _ _ ih ikh => exact ih.mul_ok ikh

end Expr

variable {ι : Type}

def codeRow (b : ℕ) (I : ι → List ℕ) : Row ι → Poly
  | [] => []
  | (a,n,i)::xs => put (I i) ((scalar b a).mul (unit b n)) (codeRow b I xs)

theorem fits_code (b : ℕ) (q : ℝ) (w : Vars) (I : ι → List ℕ) (r : Row ι) :
    Fits b q w (codeRow b I r) (weighted q (features I w) r) := by
  induction r with
  | nil => exact Fits.nil
  | cons p _ ih =>
    obtain ⟨a,n,i⟩ := p
    exact ih.put_ok (I i) ((fits_scalar b q a).mul (fits_unit b n q))

def check (b : ℕ) (I : ι → List ℕ) (r : Row ι) (a : ℕ) (E : Expr) :=
  zero b (plus (Expr.encodeAt b E) (flip (scale [] (Signed.num a) (codeRow b I r))))

theorem check_ok {b : ℕ} (hb : 1 < b) {I : ι → List ℕ} {r : Row ι} {a : ℕ}
    {E : Expr} (hc : check b I r a E = true) (q : ℝ) (w : Vars) :
    Expr.eval q w E = a * weighted q (features I w) r := by
  have h := (E.fits b q w).add_ok
    ((fits_code b q w I r).scale_ok [] (Signed.fits_num (cfg b) 1 q 0 a)).flip_ok
  have he := h.zero_ok hb hc
  rw [mono,mul_one,← sub_eq_add_neg] at he
  exact sub_eq_zero.mp he

#print axioms check_ok

end Sparse

end
end Landau.Sharp.TriMoment
