module
public import Sharp.Turn29CenterAlong
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096

namespace Dual
open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

namespace Turn

namespace Center
open Landau.Sharp.Dual.Turn.Frame
variable {d n : ℕ} {x z M p : Space d} {f : Scalar d} {i j k : Fin d}
  {ν : Curve d} {t s a b T r P : ℝ}

def label (p : Space d) (z : Space d) (i j : Fin d) := input p i j z

def tax (k : Fin d) (p z : Space d) (P c B T : ℝ) :=
  (1/order d)*(c/2)^2*(Real.exp (-2*T)^2*pairs k (label p z) +
    P*T*(B+angular k z))

def turns (f : Scalar d) : Family d :=
  fun w => rot w.1 w.2 f

theorem terminal_point (hd : 2 ≤ d) (hp : ∀ l, 0 < p l) (hP : ∀ l, p l ≤ P)
    (k : Fin d) (z x : Space d) (c T : ℝ) (f : Scalar d) :
    energy k p z P (c/2) T T (turns f) x ≤
      P*order d*debit k p c f x + P*((c/2)^2*Real.exp (-2*T)^2*pairs k (label p z)) := by
  have hq := order_pos hd
  have h := pairs_mono (k:=k) (h:=fun i j =>
      score (drift p z i j (c/2) T T) z i j (P*(c/2)) T (rot i j f) x)
    (g:=fun i j => P*(test p i j (c/2) (rot i j f) x +
      (c/2)^2*Real.exp (-2*T)^2*label p z i j))
    (fun i j hij => drift_end hp hP (indices hij).2.2 z x (c/2) T (rot i j f))
  rw [pairs_scale,pairs_add,pairs_scale] at h
  refine h.trans (le_of_eq ?_)
  rw [mul_add,add_left_inj]
  unfold debit pairs
  field_simp

theorem score_poly (L z : Space d) (i j : Fin d) (r t : ℝ) (hf : Poly n f) :
    Poly (n*2) (score L z i j r t f) := by
  have ha : Poly (n*2) (square L f) :=
    Poly.sum (F:=fun i x => (shifted L f x i)^2) Finset.univ fun k _ =>
      ((hf.dx k).sub (Poly.const n (L k))).pow 2
  have hb : Poly n (centered z i j t f) :=
    (hf.spin i j).sub ((((hf.dx j).smul (z i)).sub
      ((hf.dx i).smul (z j))).smul (Real.exp (-2*t)))
  exact ha.sub ((hb.mono (show n ≤ n*2 by omega)).smul (2*r))

theorem energy_poly (k : Fin d) (p z : Space d) (P c T : ℝ) (hf : Poly n f) :
    Poly (n*2) (energy k p z P (c/2) T T (turns f)) := by
  let F := fun i j x => missing k i j *
    score (drift p z i j (c/2) T T) z i j (P*(c/2)) T (rot i j f) x
  exact Poly.sum (F:=fun i x => ∑ j, F i j x) Finset.univ fun i _ =>
    Poly.sum (F:=F i) Finset.univ fun j _ =>
      (score_poly _ z i j _ T (hf.spin i j)).smul (missing k i j)

#print axioms energy_poly
#print axioms terminal_point

end Center
end Turn
end Dual
end
end Landau.Sharp
