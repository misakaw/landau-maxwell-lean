module
public import Sharp.Vicinity28Price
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

namespace Vicinity

variable {ρ : Measure (Space d)} {p : Space d}

def covered (ρ μ : Measure (Space d)) (t ε : ℝ) (p P : Space d) (i : Fin d) :=
  P i + floorCost μ t (Axial.timeX t) i - floorCost ρ t (Axial.timeX t) i +
    ε*t/((d:ℝ)*p i)

theorem covered_self (μ : Measure (Space d)) (t ε : ℝ) (p P : Space d) (i : Fin d) :
    covered μ μ t ε p P i = P i + ε*t/((d:ℝ)*p i) := by
  rw [covered,add_sub_cancel_right]

theorem price_add (hd : 2 ≤ d) (p : Space d) (hp : ∀ i, 0 < p i) {ε : ℝ}
    (A B : Fin d → ℝ)
    (he : ∀ i, A i = B i + p i*(ε*t/((d:ℝ)*p i))) :
    (∑ i, A i) = (∑ i, B i) + ε*t := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hh (i : Fin d) : A i = B i + ε*t/(d:ℝ) := by
    rw [he]
    have h := hp i
    field_simp
  simp only [hh,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_div_cancel₀ _ hd'.ne']

theorem covered_fee (hd : 2 ≤ d) (hp : ∀ i, 0 < p i) (ρ μ : Measure (Space d))
    (t ε : ℝ) (P : Space d) :
    allowance ρ t (Axial.timeX t) p (covered ρ μ t ε p P) =
      allowance μ t (Axial.timeX t) p P + ε*t := by
  unfold allowance
  apply price_add hd p hp
  intro i
  unfold covered
  ring

theorem covered_invoice (hd : 2 ≤ d) (hp : ∀ i, 0 < p i) (μ : Measure (Space d))
    (t ε : ℝ) (P : Space d) :
    invoice μ t p (covered μ μ t ε p P) = invoice μ t p P + ε*t := by
  unfold invoice price
  apply price_add hd p hp
  intro i
  rw [covered_self]
  ring

variable {α : Type*} {l : Filter α} {η : α → Measure (Space d)}
    {T : α → ℝ} {P : α → Space d} {v : Space d}

theorem Along.cover_limit (hd : 2 ≤ d) (h : Along η l μ)
    (hT : Tendsto T l (𝓝 t)) (ht : 0 < t) (ε : ℝ)
    (hp : ∀ i, 0 < p i) (hv : ∀ i, Tendsto (fun a => P a i) l (𝓝 (v i))) :
    Tendsto (fun a => invoice (η a) (T a) p (covered (η a) μ (T a) ε p (P a)))
      l (𝓝 (invoice μ t p v + ε*t)) := by
  rw [← covered_invoice hd hp]
  apply h.invoice_limit hd hT ht p (P:=fun a => covered (η a) μ (T a) ε p (P a))
  intro i
  exact (((hv i).add ((constant h.limit).floor_limit hd hT ht i)).sub
    (h.floor_limit hd hT ht i)).add ((hT.const_mul ε).div_const _)

#print axioms Along.cover_limit

end Vicinity

end Dual

end
end Landau.Sharp
