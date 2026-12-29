module
public import Sharp.SplitHeat29OrbitCurrent
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Dual
open Landau.Dynamics Landau.Velocity.Atom Landau.Angular
variable {n m l : ℕ} {f g : Space d → ℝ} {i j k : Fin d}

namespace SplitHeat
open Turn

namespace Orbit

variable {p M I : Space d} {c u : ℝ}

theorem angular_charge (hd : 2 ≤ d) (ht : Tails μ)
    (hb : ∀ i, i ≠ k → ScoreBound μ i (I i)) (hp : ∀ i, 0 < p i)
    (hf : Poly n f) (M : Space d) (c u : ℝ) :
    0 ≤ (∫ x, debit k p c f x ∂μ) + c*(∫ x, coldAction k f x ∂μ) +
      4*u*(∫ x, mixed k M f x ∂μ) + scatter k M p I u := by
  let R := fun i j => rot i j f
  let S := fun i j => D i (D j (R i j))
  let Z := fun i j => (∫ x, dirichlet p (R i j) x ∂μ) +
    4*(u*(M i-M j))*(∫ x, S i j x ∂μ)
  have hZ (i j : Fin d) : Mean μ (Z i j)
      (fun x => dirichlet p (R i j) x + 4*(u*(M i-M j))*S i j x) := by
    have hR : Mean μ (∫ x, dirichlet p (R i j) x ∂μ) (dirichlet p (R i j)) :=
      ⟨ht.poly (dirichlet_poly p (hf.spin i j)),rfl⟩
    have hS : Mean μ (∫ x, S i j x ∂μ) (S i j) :=
      ⟨ht.poly (((hf.spin i j).dx j).dx i),rfl⟩
    exact hR.add (hS.scale _)
  have he := (Mean.univ (fun i => Mean.univ (fun j =>
    (hZ i j).scale (missing k i j)))).scale (1/order d)
  have hx : Mean μ ((1/order d)*∑ i, ∑ j, missing k i j * Z i j)
      (fun x => debit k p c f x + c*coldAction k f x + 4*u*mixed k M f x) := by
    refine he.congr ?_
    intro x
    simp only [debit,coldAction,mixed,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [S,R,test]
    ring
  have hy : Mean μ ((∫ x, debit k p c f x ∂μ) + c*(∫ x, coldAction k f x ∂μ) +
      4*u*(∫ x, mixed k M f x ∂μ))
      (fun x => debit k p c f x + c*coldAction k f x + 4*u*mixed k M f x) := by
    have hd' : Mean μ (∫ x, debit k p c f x ∂μ) (debit k p c f) :=
      ⟨ht.poly (debit_poly k p c hf),rfl⟩
    have hc : Mean μ (∫ x, coldAction k f x ∂μ) (coldAction k f) :=
      ⟨ht.poly (cold_poly k hf),rfl⟩
    have hm : Mean μ (∫ x, mixed k M f x ∂μ) (mixed k M f) :=
      ⟨ht.poly (mixed_poly k M hf),rfl⟩
    exact (hd'.add (hc.scale c)).add (hm.scale (4*u))
  rw [← hy.value,hx.value,scatter,← mul_add]
  refine mul_nonneg (one_div_pos.mpr (order_pos hd)).le ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_nonneg fun j _ => ?_
  rw [← mul_add]
  by_cases h : missing k i j = 0
  · rw [h,zero_mul]
  refine mul_nonneg (missing_nonneg _ _ _) ?_
  exact current_charge (I:=I) ht (hb i (indices h).1) hp (hf.spin i j) j _

#print axioms angular_charge

end Orbit

end SplitHeat
end Dual
end
end Landau.Sharp
