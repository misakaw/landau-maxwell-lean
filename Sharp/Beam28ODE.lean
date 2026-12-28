module
public import Sharp.Beam28Force
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Dual

open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

variable {n m l : ℕ} {f g : Space d → ℝ} {i j : Fin d}

variable {P Q P' Q' : ℝ → ℝ} {k : Fin d}

theorem AxialData.charges (hd : 2 ≤ d) (h : AxialData μ k) (hs : Standard μ)
    (ht : 0 ≤ t) (hp : 0 ≤ P 0) (hq : 0 ≤ Q 0)
    (hP : ∀ s, HasDerivAt P (P' s) s) (hQ : ∀ s, HasDerivAt Q (Q' s) s)
    (ha : ∀ s ∈ Ioc 0 t, -4*P s + 2*Q s +
      Axial.F (order d) (thermalFactor d s) (Axial.timeX s) ≤ P' s)
    (hb : ∀ s ∈ Ioc 0 t, -2*Axial.n (order d)*Q s + 2*P s/order d +
      Axial.G (order d) (thermalFactor d s) (Axial.timeX s) ≤ Q' s) :
    Charges μ (star k) t (axis k (P t) (Q t)) := by
  have hy (s : ℝ) (i : Fin d) :
      HasDerivAt (fun s => axis k (P s) (Q s) i) (axis k (P' s) (Q' s) i) s := by
    by_cases hi : i=k
    · simpa only [axis,hi,ite_true] using hP s
    simpa only [axis,ite_eq_right hi] using hQ s
  refine charges_of_residual (P:=fun s => axis k (P s) (Q s))
    (G:=fun s => axis k (P' s) (Q' s)) hd hs ht ?_
    (fun i s _ => (hy s i).continuousAt.continuousWithinAt) (fun s _ => hy s) ?_
  · intro i
    unfold axis
    split
    · exact hp
    exact hq
  intro s hs' i
  rw [axis_loss hd,h.forcing_eq hd hs hs'.1]
  unfold axis
  split
  · exact ha s hs'
  exact hb s hs'

#print axioms AxialData.charges

end Dual

end
end Landau.Sharp
