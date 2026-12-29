module
public import Sharp.Crate29Weight
public import Sharp.Quarry29Invoice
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

/-- An entry represents a bivariate coefficient multiplied by a
monomial in the normalized scalar errors. -/
structure Entry where
  vars : List Index
  poly : Poly

abbrev Sheet := List Entry

def mon (z : Param) (w : List Index) := (w.map z).prod

inductive Reads (x y : ℝ) (z : Param) : Sheet → ℝ → Prop where
  | nil : Reads x y z [] 0
  | cons {c u : ℝ} {e : Entry} {w : Sheet} (hc : Poly.Holds config x y e.poly c)
      (hu : Reads x y z w u) : Reads x y z (e::w) (c*mon z e.vars+u)

variable {s t : Sheet}

theorem Reads.append (h : Reads x y z s a) (k : Reads x y z t b) :
    Reads x y z (s++t) (a+b) := by
  induction h with
  | nil => simpa only [List.nil_append,zero_add] using k
  | cons hc _ ih =>
    rw [List.cons_append,add_assoc]
    exact cons hc ih

theorem Reads.perm (hp : s.Perm t) (h : Reads x y z s a) : Reads x y z t a := by
  induction hp generalizing a with
  | nil => exact h
  | cons _ _ ih =>
    cases h with
    | cons hc hu => exact cons hc (ih hu)
  | swap _ _ _ =>
    cases h with
    | cons hc hu =>
      cases hu with
      | cons hc' hu' =>
        rw [add_left_comm]
        exact cons hc' (cons hc hu')
  | trans _ _ h₁ h₂ => exact h₂ (h₁ h)

def weigh (p : Poly) (v : List Index) (e : Entry) : Entry :=
  ⟨v++e.vars,p*e.poly⟩

theorem Reads.weigh {g : Poly} {c : ℝ} (h : Reads x y z s a)
    (hc : Poly.Holds config x y g c) (v : List Index) :
    Reads x y z (s.map (Market.weigh g v)) (c*mon z v*a) := by
  induction h with
  | nil => rw [List.map_nil,mul_zero]; exact nil
  | @cons b u e w hb _ ih =>
    rw [List.map_cons,mul_add,
      show c*mon z v*(b*mon z e.vars) = c*b*mon z (v++e.vars) by
        simp only [mon,List.map_append,List.prod_append];ring]
    exact cons (hc.mul hb) ih

theorem single {g : Poly} (hc : Poly.Holds config x y g a) :
    Reads x y z [⟨[],g⟩] a := by
  simpa only [mon,List.map_nil,List.prod_nil,mul_one,add_zero] using
    (Reads.cons (e:=⟨[],g⟩) hc (Reads.nil (z:=z)))

#print axioms Reads.weigh

end Market
end
end Landau.Sharp
