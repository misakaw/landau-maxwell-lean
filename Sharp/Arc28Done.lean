module
public import Sharp.Arc28Majorize
public import Sharp.AngleMix28Uniform
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Arc

open Landau.Dynamics Landau.Velocity.Atom

variable {p q x y l u v z c : ℝ}


open AngleMix

namespace Bayes

variable {n : ℕ} {w : Fin n → ℝ} {R T : Fin n → Point2 → ℝ} {S : Fin n → Point2 → Point2}

theorem cap_exists (δ C : ℝ) (hδ : 0 < δ) (hc : 1 ≤ C) :
    ∃ K, C ≤ K ∧ ComponentCap δ C K := by
  let A := 2*(C/δ)*(1+C)
  let B := 2*C*A+2*C*A^2+2*C^2/δ
  have hc' := zero_lt_one.trans_le hc
  have ha : 0 ≤ A := by unfold A; positivity
  have hb : 0 ≤ B := by unfold B; positivity
  refine ⟨C+A+B,by linarith,?_⟩
  intro P L Y m V W hp X
  have h₀ := r2_nonneg X
  have hh : 1+r2 X ≤ (1+r2 X)^2 := by nlinarith only [h₀,sq_nonneg (r2 X)]
  constructor
  · intro j
    exact (score_abs_bound_of_parameters hδ hc hp X j).trans
      (mul_le_mul (show A ≤ C+A+B by linarith) hh (by positivity) (by positivity))
  exact (logSpeed_abs_bound_of_parameters hδ hc hp X).trans
    (mul_le_mul_of_nonneg_right (show B ≤ C+A+B by linarith) (sq_nonneg _))

theorem local_domination : LocalDomination := domination_of_caps cap_exists

theorem calculus : FiniteCalculus := calculus_of_domination local_domination

#print axioms cap_exists
#print axioms local_domination
#print axioms calculus

end Bayes

end Arc

end
end Landau.Sharp
