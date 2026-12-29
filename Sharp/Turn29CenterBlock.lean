module
public import Sharp.Turn29CenterEnd
public import Sharp.Turn29CenterPoint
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

/-- Pairs are ordered. The missing entries are exactly the rotations
within the space perpendicular to the distinguished axis. -/
def pairs (k : Fin d) (h : Fin d → Space d) :=
  ∑ i, ∑ j, missing k i j * h i j

theorem pairs_nonneg {h : Fin d → Space d}
    (hp : ∀ i j, missing k i j ≠ 0 → 0 ≤ h i j) :
    0 ≤ pairs k h := by
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  by_cases h₁ : missing k i j = 0
  · rw [h₁,zero_mul]
  exact mul_nonneg (missing_nonneg k i j) (hp i j h₁)

theorem pairs_mono {h g : Fin d → Space d}
    (hp : ∀ i j, missing k i j ≠ 0 → h i j ≤ g i j) :
    pairs k h ≤ pairs k g := by
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  by_cases h₁ : missing k i j = 0
  · rw [h₁,zero_mul,zero_mul]
  exact mul_le_mul_of_nonneg_left (hp i j h₁) (missing_nonneg k i j)

theorem pairs_add (k : Fin d) (h g : Fin d → Space d) :
    pairs k (fun i j => h i j + g i j) = pairs k h + pairs k g := by
  simp only [pairs,mul_add,Finset.sum_add_distrib]

theorem pairs_scale (k : Fin d) (a : ℝ) (h : Fin d → Space d) :
    pairs k (fun i j => a*h i j) = a*pairs k h := by
  simp only [pairs,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem pairs_change {S : Set ℝ} {F : Fin d → Fin d → ℝ → Scalar d}
    {g : Fin d → Fin d → Scalar d} (k : Fin d)
    (hh : ∀ i j, Change M S t (F i j) (g i j)) :
    Change M S t (fun s x => pairs k (fun i j => F i j s x))
      (fun x => pairs k (fun i j => g i j x)) := by
  have hc (i j : Fin d) := (hh i j).scale (hasDerivWithinAt_const t S (missing k i j))
  simp only [zero_mul,zero_add] at hc
  exact Change.sum (fun i => Change.sum (hc i))

abbrev Family (d : ℕ) := (Fin d × Fin d) → Scalar d

def energy (k : Fin d) (p z : Space d) (P r T t : ℝ) (f : Family d) (x : Space d) :=
  pairs k (fun i j => score (drift p z i j r T t) z i j (P*r) t (f (i,j)) x)

def rate (k : Fin d) (M p z : Space d) (P r T t : ℝ) (f : Family d) (x : Space d) :=
  pairs k (fun i j => slopeAt M (drift p z i j r T t) z i j (P*r) t (f (i,j)) x)

theorem energy_change {S : Set ℝ} {F : (Fin d × Fin d) → ℝ → Scalar d}
    (hd : 2 ≤ d)
    (h : ∀ a, Jet S t (F a) (-Velocity.backward M (F a t) + quad 0))
    (k : Fin d) (p z : Space d) (P r T : ℝ) :
    Change M S t (fun s => energy k p z P r T s (fun a => F a s))
      (rate k M p z P r T t (fun a => F a t)) := by
  exact pairs_change k fun i j => score_change hd (h (i,j))
    (fun l => (drift_deriv p z i j l r T t).hasDerivWithinAt) i j z (P*r)

#print axioms energy_change

end Center
end Turn
end Dual
end
end Landau.Sharp
