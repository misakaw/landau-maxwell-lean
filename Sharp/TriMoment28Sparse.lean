module
public import Sharp.TriMoment28Model
@[expose] public section
namespace Landau.Sharp.TriMoment
noncomputable section
open Digits.Uni
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

open Digits
namespace Sparse

abbrev Poly := List (List ℕ × Signed)

def put (i : List ℕ) (a : Signed) : Poly → Poly
  | [] => [(i,a)]
  | (j,z)::p => if i == j then (j,a.add z)::p else (j,z)::put i a p

def plus : Poly → Poly → Poly
  | [],p => p
  | (i,a)::xs,p => put i a (plus xs p)

def flip : Poly → Poly
  | [] => []
  | (i,a)::xs => (i,a.flip)::flip xs

def insert (n : ℕ) : List ℕ → List ℕ
  | [] => [n]
  | i::xs => if n ≤ i then n::i::xs else i::insert n xs

def order : List ℕ → List ℕ
  | [] => []
  | i::xs => insert i (order xs)

theorem insert_perm (n : ℕ) (i : List ℕ) : (insert n i).Perm (n::i) := by
  induction i with
  | nil => exact List.Perm.refl _
  | cons j xs ih =>
    rw [insert]
    split
    · exact List.Perm.refl _
    · exact (List.Perm.cons j ih).trans (List.Perm.swap _ _ _)

theorem order_perm (i : List ℕ) : (order i).Perm i := by
  induction i with
  | nil => exact List.Perm.nil
  | cons j xs ih =>
    rw [order]
    exact (insert_perm _ _).trans (List.Perm.cons j ih)

def scale (i : List ℕ) (a : Signed) : Poly → Poly
  | [] => []
  | (j,t)::p => (order (i++j),a.mul t)::scale i a p

def times : Poly → Poly → Poly
  | [],_ => []
  | (i,t)::p,r => plus (scale i t r) (times p r)

def zero (b : ℕ) : Poly → Bool
  | [] => true
  | (_,a)::p => NoCarry b a && zero b p

inductive Fits (b : ℕ) (q : ℝ) (w : Vars) : Poly → ℝ → Prop where
  | nil : Fits b q w [] 0
  | cons {i : List ℕ} {a : Signed} {p : Poly} {z v : ℝ} :
      Signed.Fits (cfg b) 1 q 0 a z → Fits b q w p v →
      Fits b q w ((i,a)::p) (z*mono w i+v)

variable {b : ℕ} {q x y : ℝ} {w : Vars} {p r : Poly} {a : Signed}

theorem mono_perm {i j : List ℕ} (w : Vars) (h : i.Perm j) :
    mono w i = mono w j := by
  induction h with
  | nil => rfl
  | cons _ _ ih => rw [mono,mono,ih]
  | swap _ _ _ => rw [mono,mono,mono,mono]; ring
  | trans _ _ ih ih' => exact ih.trans ih'

theorem mono_order (w : Vars) (i j : List ℕ) :
    mono w (order (i++j)) = mono w i * mono w j := by
  rw [mono_perm w (order_perm _)]
  induction i with
  | nil => rw [List.nil_append,mono,one_mul]
  | cons k i ih => rw [List.cons_append,mono,ih,mono,mul_assoc]

theorem Fits.put_ok (i : List ℕ) (ha : Signed.Fits (cfg b) 1 q 0 a x)
    (h : Fits b q w p y) : Fits b q w (put i a p) (x*mono w i+y) := by
  induction h with
  | nil => exact Fits.cons ha Fits.nil
  | @cons j c p z v hc hp ih =>
    rw [put]
    split
    · rename_i h
      have he : i = j := beq_iff_eq.mp h
      rw [he,← add_assoc,← add_mul]
      exact Fits.cons (ha.add hc) hp
    · rw [add_left_comm]
      exact Fits.cons hc ih

theorem Fits.add_ok (hp : Fits b q w p x) (hr : Fits b q w r y) :
    Fits b q w (plus p r) (x+y) := by
  induction hp with
  | nil => rwa [zero_add,plus]
  | @cons i a p z v ha _ ih =>
    rw [plus,add_assoc]
    exact ih.put_ok i ha

theorem Fits.flip_ok (hp : Fits b q w p x) :
    Fits b q w (flip p) (-x) := by
  induction hp with
  | nil => rw [flip,neg_zero]; exact Fits.nil
  | cons ha _ ih =>
    rw [flip,neg_add,← neg_mul]
    exact Fits.cons ha.flip ih

theorem Fits.scale_ok (i : List ℕ) (ha : Signed.Fits (cfg b) 1 q 0 a x)
    (hp : Fits b q w p y) : Fits b q w (scale i a p) (x*mono w i*y) := by
  induction hp with
  | nil => rw [scale,mul_zero]; exact Fits.nil
  | @cons j c p z v hc _ ih =>
    rw [scale,mul_add,mul_mul_mul_comm x,← mono_order]
    exact Fits.cons (ha.mul hc) ih

theorem Fits.mul_ok (hp : Fits b q w p x) (hr : Fits b q w r y) :
    Fits b q w (times p r) (x*y) := by
  induction hp with
  | nil => rw [zero_mul,times]; exact Fits.nil
  | @cons i a p z v ha _ ih =>
    rw [times,add_mul]
    exact (hr.scale_ok i ha).add_ok ih

theorem Fits.zero_ok (hb : 1 < b) (hp : Fits b q w p x) (hz : zero b p = true) : x = 0 := by
  induction hp with
  | nil => rfl
  | cons ha _ ih =>
    rw [zero,Bool.and_eq_true] at hz
    rw [noCarry hb ha hz.1,zero_mul,ih hz.2,add_zero]

end Sparse

end
end Landau.Sharp.TriMoment
