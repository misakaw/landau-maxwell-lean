module
public import Sharp.WalkBound
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000


variable {d : ℕ} [NeZero d] {μ : Measure (Space d)} {t δ : ℝ}

omit [NeZero d] in
theorem continuous_backward (S : System d) (δ : ℝ) (k : ℕ)
    {f : Space d → ℝ} (hf : Continuous f) : Continuous (backward S δ k f) := by
  induction k generalizing f with
  | zero => exact hf
  | succ k ih => exact ih (S.average_continuous _ _ hf)

omit [NeZero d] in
theorem walk_sum [IsProbabilityMeasure μ] (t : ℝ) (f : BTest d) (n : ℕ)
    {S : Finset (Space d)} (hS : ∀ᵐ x ∂μ, x ∈ S) :
    walkValue μ t f n = ∑ z ∈ S, μ.real {z} *
      backward (physical μ) (mesh 1 n) (tick n t) f z := by
  have hc := continuous_backward (physical μ) (mesh 1 n) (tick n t) f.continuous
  have h := setIntegral_finset (μ := μ) S (hc.continuousOn.integrableOn_compact S.finite_toSet.isCompact)
  rw [Measure.restrict_eq_self_of_ae_mem hS] at h
  exact h

/-- An arbitrarily fine finite sum exceeds the same threshold with a
fixed positive margin if a strict violation exists. -/
theorem finite_witness {d : ℕ} (hd : 2 ≤ d) (h : Twin.bestConstant d ≠ (d:ℝ)+1) :
    letI : NeZero d := ⟨by omega⟩
    ∃ μ : Measure (Space d), Standard μ ∧
      ∃ S : Finset (Space d), S.card ≤ d*d+d+2 ∧ (∀ᵐ x ∂μ, x ∈ S) ∧
      ∃ t, Window μ t ∧ ∃ F G : Channel d → BTest d, (∀ c, KernelPair c (F c) (G c)) ∧
        ∃ ε : ℝ, 0 < ε ∧ ∀ N : ℕ, ∃ n ≥ N,
          (d:ℝ)+((d:ℝ)+1)/(Real.exp (2*t)-1)+ε <
          ∑ z ∈ S, μ.real {z} * backward (physical μ) (mesh 1 n) (tick n t)
            (payoff (prescribed μ t) F G) z := by
  have : NeZero d := ⟨by omega⟩
  have hn := mt (window_tests_iff hd).mpr h
  unfold WindowTests WalkBound at hn
  push Not at hn
  obtain ⟨ρ,hs,⟨S,hc,ha⟩,τ,ht,F,G,hg,ε,hε,hf⟩ := hn
  have := hs.prob
  refine ⟨ρ,hs,S,hc,ha,τ,ht,F,G,hg,ε,hε,?_⟩
  intro N
  obtain ⟨n,hw,hN⟩ := (hf.and_eventually ((eventually_ge_atTop N).filter_mono refine_le)).exists
  rw [walk_sum τ _ _ ha] at hw
  exact ⟨n,hN,hw⟩

#print axioms walk_sum
#print axioms finite_witness

end
end Landau.Sharp
