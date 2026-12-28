module
public import Sharp.Energy28Main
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

theorem price_with_partition (μ : Measure (Space d)) (t r : ℝ) (P I w : Space d)
    (hp : ∀ i, 0 < P i) (hw : ∀ i, 0 < w i) (hs : ∑ i, w i = 1)
    {m : ℝ} (hm : 0 < m)
    (hb : (∑ i, (I i - 1/clockVar μ t i)*P i/w i) ≤ m^2) :
    price μ t r (fun i => w i*m/P i) P I ≤ 2*((∑ i, coef μ t r i) + m) := by
  have he (i : Fin d) :
      2*coef μ t r i + (w i*m/P i*P i + 1/(w i*m/P i)*(I i-1/clockVar μ t i)) =
      2*coef μ t r i + (w i*m + ((I i-1/clockVar μ t i)*P i/w i)/m) := by
    have ha := hp i
    have hc := hw i
    field_simp
  unfold price
  simp only [he,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,
    ← Finset.sum_div,hs,one_mul]
  have hg := (div_le_iff₀ hm).mpr (by rw [← sq]; exact hb :
    (∑ i, (I i - 1/clockVar μ t i)*P i/w i) ≤ m*m)
  linarith only [hg]

def Admissible (ν : Curve d) (μ : Measure (Space d)) (t r : ℝ) (P I : Space d) : Prop :=
  ∀ p : Space d, (∀ i, 0 < p i) → 2*r*dissipationAt ν t ≤ price μ t r p P I

theorem Admissible.bound {P I : Space d} (h : Admissible ν μ t r P I)
    (hp : ∀ i, 0 < P i) (w : Space d)
    (hw : ∀ i, 0 < w i) (hs : ∑ i, w i = 1) {m : ℝ} (hm : 0 < m)
    (hb : (∑ i, (I i - 1/clockVar μ t i)*P i/w i) ≤ m^2) :
    r*dissipationAt ν t ≤ (∑ i, coef μ t r i) + m := by
  have hp' (i : Fin d) : 0 < w i*m/P i := div_pos (mul_pos (hw i) hm) (hp i)
  have ht := (h _ hp').trans (price_with_partition μ t r P I w hp hw hs hm hb)
  linarith only [ht]

#print axioms Admissible.bound

end Dual

end
end Landau.Sharp
