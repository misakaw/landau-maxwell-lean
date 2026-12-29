module
public import Sharp.Crate29Weight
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

abbrev Plan := ID → Record

structure Bill where
  body : Poly
  due : Quota

def piece (s t : Record) (e : Edge ID) : Bill :=
  let w := lead s t e
  ⟨w.code*t.graph.code config,w.err*t.norm+w.cap*t.slack⟩

def collect (z : Plan) (s : Record) : List (Edge ID) → Bill
  | [] => ⟨0,0⟩
  | e::l =>
    let p := piece s (z e.dst) e
    let q := collect z s l
    ⟨p.body+q.body,p.due+q.due⟩

def cost (j r : ℝ) (d : Data) (s t : Record) (e : Edge ID) :=
  |current j r d s t e| *t.slack.val

def income (j r : ℝ) (d : Data) (x y : ℝ) (s t : Record) (e : Edge ID) :=
  current j r d s t e * t.graph.val x y

def flow (z : Plan) (j r : ℝ) (d : Data) (x y : ℝ) (s : Record) (l : List (Edge ID)) :=
  (l.map (fun e => income j r d x y s (z e.dst) e)).sum
def debit (z : Plan) (j r : ℝ) (d : Data) (s : Record) (l : List (Edge ID)) :=
  (l.map (fun e => cost j r d s (z e.dst) e)).sum

def Bill.Controls (x y f v : ℝ) (p : Bill) :=
  ∃ b, Poly.Holds config x y p.body b ∧ |f-b|+v*y^4 ≤ p.due.val*y^4

theorem Chart.piece_control (h : Chart j x y r d) (s t : Record) (ht : t.test) (e : Edge ID) :
    (piece s t e).Controls x y (income j r d x y s t e) (cost j r d s t e) := by
  have hf := h.exact s t e
  have hb := hf.bound h.low h.high
  obtain ⟨b,hb₀,_,he⟩ := hf
  refine ⟨_,hb₀.mul (t.graph.fit _ _ _),?_⟩
  change |current j r d s t e*t.graph.val x y - b*t.graph.val x y| +
      (|current j r d s t e| *t.slack.val)*y^4 ≤
    ((lead s t e).err*t.norm + (lead s t e).cap*t.slack).val*y^4
  rw [← sub_mul,abs_mul,Quota.val_add,Quota.val_mul,Quota.val_mul,add_mul]
  apply add_le_add
  · rw [mul_right_comm _ t.norm.val]
    exact mul_le_mul he (Record.bound ht h.xbound h.low h.high) (abs_nonneg _)
      (mul_nonneg (lead s t e).err.nonneg (by positivity))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb t.slack.nonneg)
    (by positivity)

theorem Bill.add {f g u v : ℝ} {p w : Bill}
    (hp : p.Controls x y f u) (hw : w.Controls x y g v) :
    Controls x y (f+g) (u+v) ⟨p.body+w.body,p.due+w.due⟩ := by
  obtain ⟨a,ha,hf⟩ := hp
  obtain ⟨b,hb,hg⟩ := hw
  refine ⟨_,ha.add hb,?_⟩
  simp only [Quota.val_add,add_sub_add_comm,add_mul]
  rw [← add_assoc]
  have h := abs_add_le (f-a) (g-b)
  linarith only [hf,hg,h]

theorem Chart.collect_control (h : Chart j x y r d) (z : Plan) (ht : ∀ i, (z i).test)
    (s : Record) (l : List (Edge ID)) :
    (collect z s l).Controls x y (flow z j r d x y s l) (debit z j r d s l) := by
  induction l with
  | nil =>
    refine ⟨0,Poly.holds_zero _ _ _,?_⟩
    simp [collect,flow,debit,Quota.val_zero]
  | cons e l ih => exact Bill.add (h.piece_control s _ (ht e.dst) e) ih

#print axioms Chart.collect_control

end Crate
end
end Landau.Sharp
