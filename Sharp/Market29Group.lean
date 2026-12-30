module
public import Sharp.Market29Terms
@[expose] public section
namespace Landau.Sharp
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Market

open Quarry (Index Param Part bill meanParts covParts)
open Crate (Poly Quota Record config)
open Splice (ID)
variable {x y a b : ℝ} {z p : Param}

variable {s t : Sheet}

def key : List Index → ℕ
  | [] => 0
  | v::w => v.val+1+14*key w

def chooseBit (n : ℕ) (e : Entry) := decide (key e.vars / 2^(15-n) % 2 = 0)

/-- Sort by successive binary digits of a key. Efficiency is the
only reason to use this order. Combining entries still requires
literal equality of their variable lists. -/
def arrange : ℕ → Sheet → Sheet
  | 0,s => s
  | _+1,[] => []
  | _+1,[a] => [a]
  | n+1,a::b::s =>
    let l := a::b::s
    let p := chooseBit n
    arrange n (l.filter p) ++ arrange n (l.filter fun e => !p e)

theorem arrange_perm (n : ℕ) (s : Sheet) : (arrange n s).Perm s := by
  induction n generalizing s with
  | zero => exact List.Perm.refl _
  | succ n ih =>
    match s with
    | [] => exact List.Perm.refl _
    | [a] => exact List.Perm.refl _
    | a::b::s =>
      rw [arrange]
      exact ((ih _).append (ih _)).trans (List.filter_append_perm (chooseBit n) (a::b::s))

def combine (e : Entry) : Sheet → Sheet
  | [] => [e]
  | f::s =>
    if e.vars = f.vars then ⟨e.vars,e.poly+f.poly⟩::s else e::f::s

def group : Sheet → Sheet
  | [] => []
  | e::s => combine e (group s)

def collect (w : Sheet) := group (arrange 16 w)

theorem Reads.combine {e : Entry} (hc : Poly.Holds config x y e.poly a)
    (h : Reads x y z s b) : Reads x y z (Market.combine e s) (a*mon z e.vars+b) := by
  cases h with
  | nil => exact cons hc nil
  | @cons c u f r hd hu =>
    rw [Market.combine]
    split
    · rename_i he
      rw [← he,← add_assoc,← add_mul]
      exact cons (hc.add hd) hu
    exact cons hc (cons hd hu)

theorem Reads.group (h : Reads x y z s a) : Reads x y z (Market.group s) a := by
  induction h with
  | nil => exact nil
  | cons hc _ ih => exact combine hc ih

theorem Reads.collect (h : Reads x y z s a) : Reads x y z (Market.collect s) a :=
  (h.perm (arrange_perm 16 s).symm).group

def accepts (s : Sheet) := s.all fun e => e.poly.check config 4 0
def cap : Sheet → Quota
  | [] => 0
  | e::s => e.poly.size config 4 + cap s

theorem mon_cap (hz : ∀ i, |z i| ≤ 1) (w : List Index) : |mon z w| ≤ 1 := by
  induction w with
  | nil => simp [mon]
  | cons v w ih =>
    change |z v*mon z w| ≤ 1
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) ih).trans (hz v)

theorem Reads.bound (h : Reads x y z s a)
    (hx : |x| ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1) (hz : ∀ i, |z i| ≤ 1)
    (hs : accepts s) : |a| ≤ (cap s).val := by
  induction h with
  | nil => rw [cap,Quota.val_zero,abs_zero]
  | @cons c u e w hc _ ih =>
    rw [accepts,List.all_cons,Bool.and_eq_true] at hs
    obtain ⟨he,hw⟩ := hs
    rw [cap,Quota.val_add]
    refine (abs_add_le _ _).trans (add_le_add ?_ (ih hw))
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg c) (mon_cap hz _)).trans (hc.top hx hy hy' he)

#print axioms Reads.collect
#print axioms Reads.bound

end Market
end
end Landau.Sharp
