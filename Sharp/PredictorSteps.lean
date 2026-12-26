module
public import Sharp.Predictor
public import Sharp.Cutoff
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open Landau.Dynamics
open scoped ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

variable {d : ℕ} {ν : Curve d} {r s a b t : ℝ}
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Y Z : Ω → Space d}

/-- Only forward couplings and finite linear combinations of Gaussian
kernels occur in this test. No unobserved derivative or Fisher score occurs. -/
def PredictorSteps (P : Measure Ω) (ν : Curve d) (Y : Ω → Space d) (t B K : ℝ) : Prop :=
  MeasurePreserving Y P (ν t) ∧
    ∀ ε : ℝ, 0 < ε → ∃ᶠ h in 𝓝[>] (0:ℝ),
      ∃ (V : Ω → Space d) (A : Fin d → ℝ) (δ : ℝ) (F G : Fin d → BTest d),
        MeasurePreserving (travel Y V h) P (ν (t+h)) ∧ speedSq P V ≤ B ∧
        MinDiffusion (ν 0) δ ∧ (∀ i, KernelPair (.inl i) (F i) (G i)) ∧
        predictorCost P (ν t) Y V A (bandClock d δ t) F G ≤ K+ε

theorem predictor_bound (hv : MomentFlow ν) (ht : 0 < t) {B K : ℝ}
    (hs : PredictorSteps P ν Y t B K) : dissipationAt ν t ≤ K := by
  by_contra! hn
  obtain ⟨L,hL,hD⟩ := exists_between hn
  obtain ⟨h,⟨V,A,δ,F,G,hz,hb,hm,hfg,hcost⟩,hu⟩ :=
    ((hs.2 (L-K) (sub_pos.mpr hL)).and_eventually (forced_predictor hv ht hs.1 B hD)).exists
  linarith only [hu V hz hb A δ hm F G hfg,hcost]

open Landau.Velocity.Walk

theorem sharp_of_predictors [NeZero d] (hd : 2 ≤ d) (E : Experiment d)
    (hw : ∀ μ : Measure (Space d), Standard μ → FewAtoms μ → InteriorData μ →
      ∀ τ, NarrowWindow μ τ → scale τ ≤ 13/16 →
        ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
          (Y : Ω → Space d) (B : ℝ),
          PredictorSteps P (E.pathLaw μ) Y τ B (((d:ℝ)+1)/(Real.exp (2*τ)-1))) :
    Twin.bestConstant d = (d:ℝ)+1 := by
  apply (cutoff_iff hd).mpr
  intro μ hs hf hi τ hn hτ
  have := hs.prob
  have ht := hn.1.1.1
  obtain ⟨Ω,m,P,ins,Y,B,hY⟩ := hw μ hs hf hi τ hn hτ
  have h := predictor_bound (E.velocity_solution hs hd).1 ht hY
  apply (walk_iff E hd hs ht _).mp
  have hpos : 0 < Real.exp (2*τ)-1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
  rw [ScaledD,mul_comm,← le_div_iff₀ hpos]
  exact h

end
end Landau.Sharp
