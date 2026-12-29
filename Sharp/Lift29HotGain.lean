module
public import Sharp.SplitHeat29Project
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

namespace SplitHeat
namespace Hot
open Turn
variable {d n m : ℕ} {x z M p : Space d} {f g : Scalar d} {i j k : Fin d}
  {ν : Curve d} {μ : Measure (Space d)} {t s a b T r P l c v u : ℝ}

def liftAt (k : Fin d) (V : ℝ) (H : Space d) : Space d :=
  fun i => H i + if i=k then V else 0

theorem balance_lift (k : Fin d) (V : ℝ) (M H p q b I T B : Space d) (hr : 0 < r) :
    balance (adjusted M r H) p q b I T B r - 2*q k*V =
      balance (adjusted M r (liftAt k V H)) p q b I T B r := by
  have hh : 2*q k*V = ∑ i, if i=k then 2*q i*V else 0 := by simp
  rw [hh,balance,balance,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold changeRate adjusted liftAt
  by_cases hi : i=k
  · subst i
    simp only [ite_true]
    field_simp
    ring
  simp [hi]

/-- The extra subtraction from re-optimizing the two tilts. -/
def benefit (μ : Measure (Space d)) (k : Fin d) (t r : ℝ) (H p : Space d) (V : ℝ) :=
  p k * V * (2*(r*clockVarHalf μ t k - H k) + V) / clockVar μ t k

theorem enhanced (hd : 2 ≤ d) (hs : Standard μ) (ht : 0 < t)
    (k : Fin d) (V : ℝ) (I H p : Space d) (hp : ∀ i, 0 < p i) (hr : 0 < r)
    (he : ∀ i, 1/p i = 2*H i) :
    balance (adjusted (prescribed μ t) r (liftAt k V H)) p
      (tilt μ k t r (liftAt k V H) 0 p) (bias μ k t r (liftAt k V H) 0 p)
      I (clockTemp μ t) (meanSq μ t) r - (∑ i, 2*H i*I i) =
      (∑ i, (2*Delta.α μ k t r 0 0 i - p i*Delta.floor μ k t r (H i) 0 i)) -
        benefit μ k t r H p V := by
  have hb := balance_projected hd hs ht k I p hp hr (liftAt k V H) 0
  simp only [mul_zero,zero_mul,sub_zero] at hb
  have hx : benefit μ k t r H p V =
      ∑ i, if i=k then benefit μ k t r H p V else 0 := by simp
  rw [hb,hx,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i = k
  · subst i
    simp only [liftAt,ite_true]
    unfold Delta.floor Delta.α benefit
    have hv := clockVar_pos hd hs ht k
    have hp' := hp k
    have hf : 1 = 2*H k*p k := (div_eq_iff hp'.ne').mp (he k)
    rw [he k]
    field_simp
    linear_combination (2*V) * hf
  simp only [liftAt,ite_eq_right hi,sub_zero,add_zero,he]
  unfold Delta.α
  ring

#print axioms enhanced

end Hot
end SplitHeat
end Dual
end
end Landau.Sharp
