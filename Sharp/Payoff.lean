module
public import Sharp.TestProjection
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {d : ℕ} {μ : Measure (Space d)} [IsProbabilityMeasure μ]
  {c : Channel d} {U : Channel d → Space d → ℝ} {f g : Space d → ℝ}

def payoff (M : Space d) (F G : Channel d → BTest d) : BTest d :=
  ∑ c, weights M (order d) c • ((2:ℝ) • G c - F c * F c)

theorem mean_payoff (hu : WeakScores μ id U)
    (M : Space d) (F G : Channel d → BTest d)
    (ht : ∀ c, Tests c (F c) (G c)) (v : Channel d → Lp ℝ 2 μ)
    (hv : ∀ c, v c =ᵐ[μ] (F c : Space d → ℝ)) :
    Mean μ (∑ c, weights M (order d) c *
      (2 * ⟪v c,(hu c).1.toLp _⟫ - ⟪v c,v c⟫)) (payoff M F G) := by
  have he (a) : (test_mem μ (F a)).toLp _ = v a :=
    Lp.ext ((test_mem μ (F a)).coeFn_toLp.trans (hv a).symm)
  have hg (a) : Mean μ ⟪v a,(hu a).1.toLp _⟫ (G a) := by
    refine ⟨(G a).integrable _,?_⟩
    rw [← ht a μ U hu,← he a]
    exact (mean_inner (test_mem μ _) (hu a).1).value
  have hf (a) : Mean μ ⟪v a,v a⟫ (fun x => F a x * F a x) := by
    rw [← he a]
    exact mean_inner (test_mem μ _) (test_mem μ _)
  refine (Mean.univ fun a => (((hg a).scale 2).sub (hf a)).scale
    (weights M (order d) a)).congr fun x => ?_
  simp [payoff]

def DualBound (P : Measure (Space d)) (M : Space d) (B : ℝ) : Prop :=
  ∀ F G : Channel d → BTest d, (∀ c, Tests c (F c) (G c)) →
    (∫ x, payoff M F G x ∂P) ≤ B

theorem dual_le_cost (hu : WeakScores μ id U)
    (M : Space d) (hw : ∀ c, 0 ≤ weights M (order d) c) :
    DualBound μ M (scoreCost μ M 1 U) := by
  intro F G ht
  let v := fun c => (test_mem μ (F c)).toLp _
  rw [(mean_payoff hu M F G ht v (fun c => (test_mem μ (F c)).coeFn_toLp)).value]
  refine Finset.sum_le_sum fun c _ => ?_
  have he : scaling (1:ℝ) c = 1 := by cases c <;> rfl
  have hi : (∫ x, U c x ^ 2 ∂μ) = ⟪(hu c).1.toLp _,(hu c).1.toLp _⟫ := by
    simp_rw [pow_two]
    exact (mean_inner (hu c).1 (hu c).1).value
  rw [he,one_pow,div_one,hi]
  apply mul_le_mul_of_nonneg_left _ (hw c)
  have hp := real_inner_self_nonneg (x := v c - (hu c).1.toLp _)
  rw [inner_sub_left,inner_sub_right,inner_sub_right,real_inner_comm (v c) ((hu c).1.toLp _)] at hp
  linarith only [hp]

#print axioms mean_payoff
#print axioms dual_le_cost
end
end Landau.Sharp
