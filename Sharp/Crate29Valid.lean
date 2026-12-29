module
public import Sharp.Crate29Bill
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
def residual (b : Bill) (s : Record) := b.body - s.graph.tangent config s.time
def budget (s : Record) := s.slack*Quota.unit (s.time+4)

def accept (p : Bill) (s : Record) : Bool :=
  let g := residual p s
  g.check config 10 4 && ((g.size config 10)+p.due).lt (budget s)

def valid (z : Plan) (s : Record) (l : List (Edge ID)) : Bool :=
  (l.all fun e => connect s (z e.dst) e) && accept (collect z s l) s

def zeroTest (s : Record) (n : ℕ) : Bool :=
  let g := (if s.time = 0 then s.graph.origin config else 0) - Poly.num n
  g.check config 1 0 && decide ((g.size config 1).num = 0)

def verify (z : Plan) (i : ID) (l : List (Edge ID)) (n : ℕ) : Bool :=
  (z i).test && zeroTest (z i) n && valid z (z i) l

theorem zero_ok {s : Record} {n : ℕ} (hx : |x| ≤ 1)
    (ht : zeroTest s n) (hn : n ≠ 0 → s.dist = 0) (j S : ℝ) :
    s.trial x j S 0 = (n:ℝ) := by
  let p := if s.time = 0 then s.graph.origin config else 0
  let v := if s.time = 0 then s.graph.start x else 0
  have h : Poly.Holds config x 0 p v := by
    dsimp only [p,v]
    split
    · exact s.graph.fit_start _ _ _
    exact Poly.holds_zero _ _ _
  have hm := h.sub (Poly.holds_num config x 0 n)
  change ((p-Poly.num n).check config 1 0 &&
    decide (((p-Poly.num n).size config 1).num = 0)) = true at ht
  rw [Bool.and_eq_true,decide_eq_true_eq] at ht
  have ha := hm.top hx le_rfl zero_le_one ht.1
  rw [Quota.val,ht.2,Nat.cast_zero,zero_div,abs_nonpos_iff,sub_eq_zero] at ha
  rw [Record.trial,mul_zero,Curve.at_zero]
  by_cases he : s.time = 0
  · simp only [v,he,↓reduceIte] at ha
    rw [he,pow_zero,mul_one,ha]
    by_cases hz : n = 0
    · simp [hz]
    rw [hn hz,pow_zero,one_mul]
  simp only [v,he,↓reduceIte] at ha
  rw [zero_pow he,mul_zero,zero_mul,ha]

theorem Chart.valid_bound (h : Chart j x y r d) (hy : 0 < y)
    {z : Plan} (ht : ∀ i, (z i).test) {s : Record} {l : List (Edge ID)}
    (hc : valid z s l) :
    |flow z j r d x y s l-s.graph.jet x y s.time| + debit z j r d s l*y^4 <
      (s.slack.val*(s.time+4:ℕ))*y^4 := by
  let b := collect z s l
  obtain ⟨u,hu,hb⟩ := h.collect_control z ht s l
  have hp := hu.sub (s.graph.fit_jet config x y s.time)
  have ha : accept b s := (Bool.and_eq_true_iff.mp hc).2
  obtain ⟨hg,hh⟩ := Bool.and_eq_true_iff.mp ha
  have he := hp.bound h.xbound h.low h.high hg
  have hv := mul_lt_mul_of_pos_right (Quota.of_lt hh) (pow_pos hy 4)
  rw [Quota.val_add,budget,Quota.val_mul,Quota.val_unit,add_mul] at hv
  have hf := abs_sub_le (flow z j r d x y s l) u (s.graph.jet x y s.time)
  unfold residual at hv
  unfold b at hv
  linarith only [hf,he,hb,hv]

#print axioms Chart.valid_bound
#print axioms zero_ok

end Crate
end
end Landau.Sharp
