module
public import Sharp.Crate29Gauge
public import Mathlib.Tactic.LinearCombination
@[expose] public section
namespace Landau.Sharp
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Crate

open Splice (ID Edge Letter letter applyRow)
open Sill (Data)
open Digits
variable {x y r j S : ℝ} {d : Data}
/-- An entry of the cubic approximation. dist records the power
of j, time the power of the path parameter. error is in units 10⁻⁷. -/
structure Record where
  graph : Curve
  time : ℕ
  dist : ℕ
  error : ℕ
  norm : Quota

namespace Record
def slack (s : Record) := Quota.frac s.error 10000000
def size (s : Record) (j : ℝ) := j^s.dist*s.slack.val
def test (s : Record) : Bool :=
  let f := s.graph.code config
  f.check config 4 0 && (f.size config 4).le s.norm && decide (0 < s.error)

theorem bound {s : Record} (h : s.test) (hx : |x| ≤ 1) (hy : 0 ≤ y) (hy₁ : y ≤ 1) :
    |s.graph.val x y| ≤ s.norm.val := by
  simp only [test,Bool.and_eq_true] at h
  exact ((s.graph.fit config x y).top hx hy hy₁ h.1.1).trans (Quota.of_le h.1.2)

theorem positive {s : Record} (h : s.test) (hj : 0 < j) : 0 < s.size j := by
  have hv := of_decide_eq_true (Bool.and_eq_true_iff.mp h).2
  rw [size,slack,Quota.val_frac _ (by decide)]
  positivity

def trial (s : Record) (x j S r : ℝ) :=
  j^s.dist * r^s.time * s.graph.val x (S*r)

def rate (s : Record) (x j S r : ℝ) :=
  j^s.dist * r^s.time * s.graph.jet x (S*r) s.time

end Record

def order : List Letter → ℕ
  | [] => 0
  | l::u => grade l+order u

variable {s t : Record} {e : Edge ID}

def connect (s t : Record) (e : Edge ID) : Bool :=
  decide (s.dist ≤ e.power+t.dist) &&
  decide (s.time+e.symbols.length = 1+t.time+order e.symbols)

def shift (s t : Record) (e : Edge ID) := e.power+t.dist-s.dist

def lead (s t : Record) (e : Edge ID) :=
  factor e.sign (shift s t e) e.symbols

def current (j r : ℝ) (d : Data) (s t : Record) (e : Edge ID) :=
  (e.sign:ℝ)*j^shift s t e*(e.symbols.map (normalized d r)).prod

theorem Chart.exact (h : Chart j x y r d) (s t : Record) (e : Edge ID) :
    Tube.Hit config x y (lead s t e) (current j r d s t e) :=
  h.hit_factor _ _ _

theorem product (hr : 0 < r) (d : Data) (w : List Letter) :
    r^order w * (w.map (normalized d r)).prod =
      r^w.length * (w.map (letter d)).prod := by
  induction w with
  | nil => rfl
  | cons l w ih =>
    rw [order,List.length_cons,List.map_cons,List.map_cons,List.prod_cons,
      List.prod_cons,pow_add,pow_succ,mul_mul_mul_comm,ih,normalized,
      mul_div_cancel₀ _ (pow_pos hr _).ne']
    ring

theorem transition {q : ℕ} (hr : 0 < r) (hc : connect s t e)
    (hj : j = (q:ℝ)⁻¹) (d : Data) :
    r * e.val q d * (j^t.dist*r^t.time) =
      j^s.dist*r^s.time*current j r d s t e := by
  simp only [connect,Bool.and_eq_true,decide_eq_true_eq] at hc
  have h1 : j^e.power*j^t.dist = j^s.dist*j^shift s t e := by
    rw [← pow_add,← pow_add,shift,Nat.add_sub_of_le hc.1]
  have h2 : r^s.time*(e.symbols.map (normalized d r)).prod =
      r*r^t.time*(e.symbols.map (letter d)).prod := by
    apply mul_left_cancel₀ (pow_pos hr e.symbols.length).ne'
    rw [← mul_assoc,← pow_add,add_comm e.symbols.length,hc.2,pow_add,pow_add,pow_one,
      mul_assoc _ (r^order e.symbols),product hr]
    ring
  rw [Splice.Edge.val,← hj,current]
  linear_combination
    r*(e.sign:ℝ)*r^t.time*(e.symbols.map (letter d)).prod*h1 -
    (e.sign:ℝ)*j^s.dist*j^shift s t e*h2

#print axioms transition

end Crate
end
end Landau.Sharp
