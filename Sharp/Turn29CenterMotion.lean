module
public import Sharp.Turn29CenterShift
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

variable {S : Set ℝ} {F : ℝ → Scalar d}

def centered (z : Space d) (i j : Fin d) (t : ℝ) (f : Scalar d) (x : Space d) :=
  rot i j f x - Real.exp (-2*t)*(z i*D j f x - z j*D i f x)

def forcing (M z : Space d) (i j : Fin d) (t : ℝ) (f : Scalar d) (x : Space d) :=
  2*(M i-M j)*D i (D j f) x +
  2*(1/order d)*Real.exp (-2*t)*(z i*axis f x j-z j*axis f x i)

theorem drift_change (hd : 2 ≤ d) (h : Jet S t F (-Velocity.backward M (F t) + quad 0))
    (i j : Fin d) (z : Space d) :
    Change M S t (fun s => centered z i j s (F s))
      (forcing M z i j t (F t)) := by
  have hw : HasDerivWithinAt (fun s => Real.exp (-2*s))
      (-2*Real.exp (-2*t)) S t := by
    apply HasDerivAt.hasDerivWithinAt
    convert ((hasDerivAt_id' t).const_mul (-2)).exp using 1
    ring
  have hh := ((coordinate hd h j).scale (hasDerivWithinAt_const t S (z i))).sub
    ((coordinate hd h i).scale (hasDerivWithinAt_const t S (z j)))
  convert (rot_change h i j).sub (hh.scale hw) using 1
  · rfl
  funext x
  unfold forcing
  ring

def score (L z : Space d) (i j : Fin d) (r t : ℝ) (f : Scalar d) (x : Space d) :=
  square L f x - 2*r*centered z i j t f x

def slopeAt (M L z : Space d) (i j : Fin d) (r t : ℝ) (f : Scalar d) (x : Space d) :=
  gradRate M f x (shifted L f x) - 2*r*forcing M z i j t f x

theorem score_change (hd : 2 ≤ d) (h : Jet S t F (-Velocity.backward M (F t) + quad 0))
    {L : ℝ → Space d} (hL : ∀ i, HasDerivWithinAt (fun s => L s i) (2*L t i) S t)
    (i j : Fin d) (z : Space d) (r : ℝ) :
    Change M S t (fun s => score (L s) z i j r s (F s))
      (slopeAt M (L t) z i j r t (F t)) := by
  have hu := (square_change hd h hL).sub ((drift_change hd h i j z).scale
    (hasDerivWithinAt_const t S (2*r)))
  simp only [zero_mul,zero_add] at hu
  exact hu

#print axioms drift_change
#print axioms score_change

end Center
end Turn
end Dual
end
end Landau.Sharp
