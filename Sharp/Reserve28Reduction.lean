module
public import Sharp.Weight28ODE
public import Sharp.Reserve28Rate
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

def forcing (μ : Measure (Space d)) (L : Fin d → Space d) (t : ℝ) (i : Fin d) :=
  loss (base μ t) i + tariff μ L t i - rateBase μ t i

theorem loss_add (u v : Space d) (i : Fin d) :
    loss (fun j => u j + v j) i = loss u i + loss v i := by
  unfold loss others
  rw [Finset.sum_add_distrib]
  ring

theorem charges_of_residual (hd : 2 ≤ d) (hs : Standard μ) {L : Fin d → Space d}
    {P G : ℝ → Space d} {T : ℝ} (ht : 0 ≤ T)
    (h₀ : ∀ i, 0 ≤ P 0 i) (hc : ∀ i, ContinuousOn (fun s => P s i) (Icc 0 T))
    (hD : ∀ s ∈ Ioc 0 T, ∀ i, HasDerivAt (fun t => P t i) (G s i) s)
    (hG : ∀ s ∈ Ioc 0 T, ∀ i, loss (P s) i + forcing μ L s i ≤ G s i) :
    Charges μ L T (P T) := by
  refine charges_of_ode (F:=fun t i => P t i + base μ t i)
    (G:=fun t i => G t i + rateBase μ t i) hd ?_ ?_ ?_ ?_ ?_ ht
  · intro i
    rw [base_zero,add_zero]
    exact h₀ i
  · exact fun i => (hc i).add (base_cont hd hs T i)
  · exact fun s h i => (hD s h i).add (base_deriv hd hs h.1 i)
  · intro s h i
    rw [loss_add]
    have hj := hG s h i
    unfold forcing at hj
    linarith only [hj]
  exact fun _ => le_rfl

#print axioms charges_of_residual

end Dual

end
end Landau.Sharp
