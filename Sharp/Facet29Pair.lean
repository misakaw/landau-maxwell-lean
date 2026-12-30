module
public import Sharp.Market29Window
public import Sharp.Pack29Rectangle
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

/-- An expression, the bound on its nominal value and a separate
absolute error allowance, all on the same chart. -/
structure Pair where
  expr : Expr
  cap : Quota
  err : Quota

namespace Pair

def add (f g : Pair) := mk (f.expr+g.expr) (f.cap+g.cap) (f.err+g.err)
def mul (f g : Pair) := mk (f.expr*g.expr) (f.cap*g.cap)
  (f.err*g.cap+(f.cap+f.err)*g.err)
def neg (f : Pair) := mk (-f.expr) f.cap f.err
instance : Add Pair := ⟨add⟩
instance : Mul Pair := ⟨mul⟩
instance : Neg Pair := ⟨neg⟩
instance : Sub Pair := ⟨fun f g => f + -g⟩

def val (j t v : ℝ) (f : Pair) := f.expr.eval 0 j t v
def Tracks (j t v : ℝ) (f : Pair) (r : ℝ) :=
  |f.val j t v| ≤ f.cap.val ∧ |r-f.val j t v| ≤ f.err.val
variable {f g : Pair}

theorem Tracks.neg (h : Tracks j t v f r) : Tracks j t v (-f) (-r) := by
  change |-f.val j t v| ≤ f.cap.val ∧ |-r - -f.val j t v| ≤ f.err.val
  rw [abs_neg,neg_sub_neg,abs_sub_comm]
  exact h

theorem Tracks.add (h : Tracks j t v f r) (k : Tracks j t v g s) :
    Tracks j t v (f+g) (r+s) := by
  change |f.val j t v+g.val j t v| ≤ (f.cap+g.cap).val ∧
    |r+s-(f.val j t v+g.val j t v)| ≤ (f.err+g.err).val
  rw [Quota.val_add,Quota.val_add,add_sub_add_comm]
  exact ⟨(abs_add_le _ _).trans (add_le_add h.1 k.1),
    (abs_add_le _ _).trans (add_le_add h.2 k.2)⟩

theorem Tracks.sub (h : Tracks j t v f r) (k : Tracks j t v g s) :
    Tracks j t v (f-g) (r-s) := by
  rw [sub_eq_add_neg r]
  exact h.add k.neg

theorem Tracks.bound (h : Tracks j t v f r) : |r| ≤ (f.cap+f.err).val := by
  rw [Quota.val_add,add_comm]
  have hm := abs_sub_le r (f.val j t v) 0
  rw [sub_zero,sub_zero] at hm
  exact hm.trans (add_le_add h.2 h.1)

theorem Tracks.mul (h : Tracks j t v f r) (k : Tracks j t v g s) :
    Tracks j t v (f*g) (r*s) := by
  change |f.val j t v*g.val j t v| ≤ (f.cap*g.cap).val ∧
    |r*s-f.val j t v*g.val j t v| ≤ (f.err*g.cap+(f.cap+f.err)*g.err).val
  rw [Quota.val_mul,abs_mul,Quota.val_add,Quota.val_mul,Quota.val_mul]
  refine ⟨mul_le_mul h.1 k.1 (abs_nonneg _) (Quota.nonneg _),?_⟩
  rw [show r*s-f.val j t v*g.val j t v =
    (r-f.val j t v)*g.val j t v+r*(s-g.val j t v) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul h.2 k.1 (abs_nonneg _) (Quota.nonneg _))
    (mul_le_mul h.bound k.2 (abs_nonneg _) (Quota.nonneg _))

theorem exact_val {a : Expr} {C : Quota} (hc : |r| ≤ C.val) (he : a.eval 0 j t v = r) :
    Tracks j t v ⟨a,C,0⟩ r := by
  simp only [Tracks,val,he,sub_self,abs_zero,Quota.val_zero,le_refl,and_true]
  exact hc

#print axioms Tracks.mul
end Pair

end Facet
end
end Landau.Sharp
