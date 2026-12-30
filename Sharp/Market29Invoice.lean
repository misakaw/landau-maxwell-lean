module
public import Sharp.Market29Terms
public import Sharp.Market29Window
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

variable {s : Sheet}

def multiply (i : Index) (s : Sheet) :=
  s.map (weigh (box i).code []) ++
  s.map (weigh (Poly.scale (box i).radius 1) [i])

def product : List Index → Sheet → Sheet
  | [],s => s
  | i::v,s => multiply i (product v s)

theorem Reads.multiply (h : Reads x y z s a) (hp : Gives p x z) (i : Index) :
    Reads x y z (Market.multiply i s) (p i*a) := by
  have hc := (box i).encode x y
  have hw := (Poly.holds_one config x y).scale (box i).radius
  rw [Window.radius_val,mul_one] at hw
  have hh := (h.weigh hc []).append (h.weigh hw [i])
  rw [hp.2 i, Window.val, add_mul]
  simpa only [mon,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] using! hh

theorem Reads.product (h : Reads x y z s a) (hp : Gives p x z) (v : List Index) :
    Reads x y z (Market.product v s) ((v.map p).prod*a) := by
  induction v with
  | nil => simpa only [List.map_nil,List.prod_nil,one_mul] using! h
  | cons i v ih =>
    rw [List.map_cons,List.prod_cons,mul_assoc]
    exact ih.multiply hp i

abbrev Plan := ID → Record

def values (m : Plan) (x y : ℝ) := fun i => (m i).graph.val x y
def term (m : Plan) (u : Part) :=
  product u.vars [⟨[],Poly.num u.coeff*(m u.axis).graph.code config⟩]
def invoice (m : Plan) : List Part → Sheet
  | [] => []
  | u::s => term m u ++ invoice m s

theorem term_reads (hp : Gives p x z) (m : Plan) (u : Part) (y : ℝ) :
    Reads x y z (term m u) (u.fee p*values m x y u.axis) := by
  have hc := (Poly.holds_num config x y u.coeff).mul ((m u.axis).graph.fit _ _ _)
  have ha := (single (z:=z) hc).product hp u.vars
  rw [Part.fee,mul_assoc,mul_left_comm]
  exact ha

theorem invoice_reads (hp : Gives p x z) (m : Plan) (s : List Part) (y : ℝ) :
    Reads x y z (invoice m s) (bill p (values m x y) s) := by
  induction s with
  | nil => simp only [bill,List.map_nil,List.sum_nil]; exact .nil
  | cons u s ih => exact (term_reads hp m u y).append ih

#print axioms invoice_reads

end Market
end
end Landau.Sharp
