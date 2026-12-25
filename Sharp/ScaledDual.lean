module
public import Sharp.PullTest
public import Sharp.Remaining
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000


variable {d : ℕ} [NeZero d] (E : Experiment d) {μ ρ : Measure (Space d)} {t : ℝ}


theorem scaled_dual (hd : 2 ≤ d) (hs : Standard μ) (ht : 0 < t) (C : ℝ) :
    ScaledD (E.pathLaw μ) t ≤ C ↔
    DualBound (E.pathLaw μ t) (prescribed μ t) ((d:ℝ)+C/(Real.exp (2*t)-1)) := by
  have := hs.prob
  obtain ⟨hv,he⟩ := E.velocity_solution hs hd
  have h := dual_iff hv ht ((d:ℝ)+C/(Real.exp (2*t)-1))
  rw [he] at h
  have hp : 0 < Real.exp (2*t)-1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
  rw [← h,ScaledD,mul_comm,← le_div_iff₀ hp]
  constructor <;> intro ha <;> linarith

theorem scaled_violation (hd : 2 ≤ d) (hs : Standard μ) (ht : 0 < t) (C : ℝ) :
    C < ScaledD (E.pathLaw μ) t ↔
    ∃ F G : Channel d → BTest d, (∀ c, Tests c (F c) (G c)) ∧
    (d:ℝ)+C/(Real.exp (2*t)-1) <
      ∫ z, pullTest E μ t (payoff (prescribed μ t) F G) z ∂μ := by
  rw [← not_le,scaled_dual E hd hs ht C,DualBound]
  push Not
  simp_rw [pullTest_integral E hs (μ := μ) rfl t]

omit [NeZero d] in
theorem diffusion_match (he : ∀ i, diagonal ρ i = diagonal μ i) :
    diffusivity ρ = diffusivity μ := by
  funext i
  rw [diffusivity,diffusivity,he]

theorem violation_transfer (hd : 2 ≤ d) (hs : Standard μ) (ht : 0 < t)
    {C : ℝ} (h : C < ScaledD (E.pathLaw μ) t) :
    ∃ f : Space d → ℝ, Continuous f ∧ (∀ ρ : Measure (Space d), Standard ρ →
    (∀ i, diagonal ρ i = diagonal μ i) → (∫ x, f x ∂μ) ≤ ∫ x, f x ∂ρ →
    C < ScaledD (E.pathLaw ρ) t) := by
  obtain ⟨F,G,hfg,hpay⟩ := (scaled_violation E hd hs ht C).mp h
  let f := payoff (prescribed μ t) F G
  refine ⟨pullTest E μ t f,pullTest_continuous E μ t f,?_⟩
  intro ρ hρ he hi
  have hm := diffusion_match he
  have hp : prescribed ρ t = prescribed μ t := by
    funext i
    rw [prescribed,prescribed,hm]
  apply (scaled_violation E hd hρ ht C).mpr
  refine ⟨F,G,hfg,?_⟩
  rw [hp,pullTest_integral E hρ (μ := ρ) rfl]
  rw [pullTest_integral E hρ hm t f] at hi
  exact hpay.trans_le hi

#print axioms scaled_dual
#print axioms violation_transfer

end
end Landau.Sharp
