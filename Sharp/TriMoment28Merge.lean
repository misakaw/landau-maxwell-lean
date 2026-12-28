module
public import Sharp.TriMoment28Expr
@[expose] public section
namespace Landau.Sharp.TriMoment
noncomputable section
open Digits.Uni
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

open Digits
namespace Sparse

/-- A sorting hint for monomials of small degree. Correctness never
depends on distinct keys receiving distinct ranks. -/
def rank : List ℕ → ℕ
  | [] => 0
  | i::xs => (5^11 - 5^(10-i)) + rank xs

def merge : ℕ → Poly → Poly → Poly
  | 0,p,r => plus p r
  | _+1,[],r => r
  | _+1,t::p,[] => t::p
  | n+1,(i,a)::p,(j,b)::r =>
    if i == j then (i,a.add b)::merge n p r
    else if rank i < rank j then (i,a)::merge n p ((j,b)::r)
    else (j,b)::merge n ((i,a)::p) r

variable {b : ℕ} {q x y : ℝ} {w : Vars} {p r : Poly}

theorem Fits.merge_ok (hp : Fits b q w p x) (hr : Fits b q w r y) (n : ℕ) :
    Fits b q w (merge n p r) (x+y) := by
  induction n generalizing x y p r with
  | zero => exact hp.add_ok hr
  | succ n ih =>
    cases hp with
    | nil => rwa [merge,zero_add]
    | @cons i a p v z ha hp =>
      cases hr with
      | nil => rw [merge,add_zero]; exact Fits.cons ha hp
      | @cons j c r u t hc hr =>
        rw [merge]
        split
        · rename_i he
          have hh := beq_iff_eq.mp he
          subst j
          rw [add_add_add_comm,← add_mul]
          exact Fits.cons (ha.add hc) (ih hp hr)
        split
        · rw [add_assoc]
          exact Fits.cons ha (ih hp (Fits.cons hc hr))
        · rw [add_left_comm]
          exact Fits.cons hc (ih (Fits.cons ha hp) hr)

def mulFast : Poly → Poly → Poly
  | [],_ => []
  | (i,t)::p,r => merge 400 (scale i t r) (mulFast p r)

theorem Fits.mulFast_ok (hp : Fits b q w p x) (hr : Fits b q w r y) :
    Fits b q w (mulFast p r) (x*y) := by
  induction hp with
  | nil => rw [zero_mul,mulFast]; exact Fits.nil
  | @cons i a p z v ha _ ih =>
    rw [mulFast,add_mul]
    exact (hr.scale_ok i ha).merge_ok ih _

namespace Expr

def fast (b : ℕ) : Expr → Poly
  | val n => [([],Signed.num n)]
  | clock n => [([],unit b n)]
  | atom i => [([i],Signed.num 1)]
  | add A B => merge 400 (fast b A) (fast b B)
  | sub A B => merge 400 (fast b A) (flip (fast b B))
  | neg A => flip (fast b A)
  | mul A B => mulFast (fast b A) (fast b B)

theorem fits_fast (b : ℕ) (q : ℝ) (w : Vars) (A : Expr) :
    Fits b q w (fast b A) (eval q w A) := by
  induction A with
  | val n =>
    simpa only [fast,eval,mono,mul_one,add_zero] using
      (Fits.cons (i:=[]) (w:=w) (Signed.fits_num (cfg b) 1 q 0 n) Fits.nil)
  | clock n =>
    simpa only [fast,eval,mono,mul_one,add_zero] using
      (Fits.cons (i:=[]) (w:=w) (fits_unit b n q) Fits.nil)
  | atom i =>
    simpa only [fast,eval,mono,mul_one,add_zero,Nat.cast_one,one_mul] using
      (Fits.cons (i:=[i]) (w:=w) (Signed.fits_num (cfg b) 1 q 0 1) Fits.nil)
  | add _ _ ih ikh => exact ih.merge_ok ikh 400
  | sub _ _ ih ikh => rw [eval,sub_eq_add_neg]; exact ih.merge_ok ikh.flip_ok 400
  | neg _ ih => exact ih.flip_ok
  | mul _ _ ih ikh => exact ih.mulFast_ok ikh

end Expr

variable {ι : Type}

def fastRow (b : ℕ) (I : ι → List ℕ) : Row ι → Poly
  | [] => []
  | (a,n,i)::xs => merge 1 [(I i,(scalar b a).mul (unit b n))] (fastRow b I xs)

theorem fits_row (b : ℕ) (q : ℝ) (w : Vars) (I : ι → List ℕ) (r : Row ι) :
    Fits b q w (fastRow b I r) (weighted q (features I w) r) := by
  induction r with
  | nil => exact Fits.nil
  | cons p _ ih =>
    obtain ⟨a,n,i⟩ := p
    have hh := Fits.cons (w:=w) (i:=I i) ((fits_scalar b q a).mul (fits_unit b n q)) Fits.nil
    rw [add_zero] at hh
    exact hh.merge_ok ih 1

def fastCheck (b : ℕ) (I : ι → List ℕ) (r : Row ι) (a : ℕ) (E : Expr) :=
  zero b (merge 400 (Expr.fast b E) (flip (scale [] (Signed.num a) (fastRow b I r))))

theorem fastCheck_ok {b : ℕ} (hb : 1 < b) {I : ι → List ℕ} {r : Row ι} {a : ℕ}
    {E : Expr} (hc : fastCheck b I r a E = true) (q : ℝ) (w : Vars) :
    Expr.eval q w E = a * weighted q (features I w) r := by
  have h := (E.fits_fast b q w).merge_ok
    ((fits_row b q w I r).scale_ok [] (Signed.fits_num (cfg b) 1 q 0 a )).flip_ok 400
  have he := h.zero_ok hb hc
  rw [mono,mul_one,← sub_eq_add_neg] at he
  exact sub_eq_zero.mp he

#print axioms fastCheck_ok

end Sparse

end
end Landau.Sharp.TriMoment
