module
public import Sharp.Weight28Invoice
public import Sharp.Weight28Ready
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

def loss (v : Space d) (i : Fin d) := -4*v i + 2*(1/order d)*others v i

theorem evolve_pair (hd : 2 ≤ d) (p : Space d) (T s : ℝ)
    {F : ℝ → Space d} {G : Space d} (he : ∀ i, HasDerivAt (fun t => F t i) (G i) s) :
    HasDerivAt (fun t => ∑ i, evolve p T t i * F t i)
      (∑ i, evolve p T s i * (G i - loss (F s) i)) s := by
  apply (HasDerivAt.fun_sum (u:=Finset.univ) fun i _ =>
    (evolve_deriv hd p T s i).mul (he i)).congr_deriv
  have eq (i : Fin d) :
      (4*evolve p T s i-2*(1/order d)*others (evolve p T s) i) * F s i + evolve p T s i * G i =
        evolve p T s i * (G i+4*F s i) - 2*(1/order d)*(others (evolve p T s) i * F s i) := by ring
  have eq' (i : Fin d) :
      evolve p T s i * (G i - loss (F s) i) =
        evolve p T s i * (G i+4*F s i) - 2*(1/order d)*(evolve p T s i * others (F s) i) :=
    by unfold loss;ring
  simp only [eq,eq',Finset.sum_sub_distrib,← Finset.mul_sum,switch_others]

def tariff (μ : Measure (Space d)) (L : Fin d → Space d) (t : ℝ) : Space d :=
  levy L (prescribed μ t) (driftRate (prescribed μ t) (order d)) (clockTemp μ t)
    (Axial.r (Axial.timeX t)) (Axial.timeX t)

theorem charges_of_ode (hd : 2 ≤ d) {L : Fin d → Space d} {P : Space d}
    {F G : ℝ → Space d} {T : ℝ}
    (h₀ : ∀ i, 0 ≤ F 0 i) (hc : ∀ i, ContinuousOn (fun s => F s i) (Icc 0 T))
    (hD : ∀ s ∈ Ioc 0 T, ∀ i, HasDerivAt (fun t => F t i) (G s i) s)
    (hG : ∀ s ∈ Ioc 0 T, ∀ i, loss (F s) i + tariff μ L s i ≤ G s i)
    (hb : ∀ i, F T i ≤ P i + floorCost μ T (Axial.timeX T) i) (ht : 0 ≤ T) :
    Charges μ L T P := by
  intro p hp
  refine ⟨fun t => ∑ i, evolve p T t i * F t i,?_,?_,?_,?_⟩
  · exact Finset.sum_nonneg (fun i _ => mul_nonneg (evolve_pos hd hp ht i).le (h₀ i))
  · exact continuousOn_finsetSum _ (fun i _ => ContinuousOn.mul
      (fun s _ => (evolve_deriv hd p T s i).continuousAt.continuousWithinAt) (hc i))
  · intro s hs
    refine ⟨_,evolve_pair hd p T s (hD s hs),?_⟩
    unfold Scheme.charge
    rw [bill_levy]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (le_sub_iff_add_le'.mpr (hG s hs i)) (evolve_pos hd hp hs.2 i).le
  dsimp only
  rw [evolve_top]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hb i) (hp i).le

#print axioms charges_of_ode

end Dual

end
end Landau.Sharp
