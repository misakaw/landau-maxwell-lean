module

public import Landau.Results

@[expose] public section

/-!
Comparison with a variable constant. The static input is imposed only
on the regular slices of the Gaussian approximations. This also permits
symmetry restrictions, which need not hold for every density.
-/

namespace Landau.Velocity
open MeasureTheory Set Filter Topology Dynamics
open scoped ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace Improved

variable {d : ℕ} {ν : Curve d} {a b C : ℝ} {f : ℝ → Space d → ℝ}

def RateBound (C : ℝ) (u : Space d → ℝ) :=
  phi u (diffusion u) (order d) + 2 * production u (diffusion u) (order d)
    + 2 * production u (diffusion u) (order d) ^ 2 / C ≤ 0

def Static (d : ℕ) (C : ℝ) : Prop :=
  ∀ {u : Space d → ℝ}, IsProbabilityMeasure (law u) → Regular u →
    (∑ i, temp u i = (d:ℝ)) → RateBound C u

def Along (C : ℝ) (ν : Curve d) (a b : ℝ) : Prop :=
  ∀ n t, t ∈ Icc a b →
    let u := logMix (ν t) (regR n) (regS n)
    IsProbabilityMeasure (law u) → Regular u → (∑ i, temp u i = (d:ℝ)) → RateBound C u

theorem on_interval (h : MomentFlow ν) (hC : 0 < C) (ha : 0 ≤ a)
    (hab : a ≤ b) (hs : Along C ν a b) (n : ℕ) :
    smoothedProduction (ν b) (regR n) (regS n) ≤
      decayProfile C (b-a) (smoothedProduction (ν a) (regR n) (regS n)) := by
  have hf := h.smoothed (b := b) (rescaling_reg n) ha
  let M := flowCoeff ν (regR n) (regS n)
  let U := flowLog ν (regR n) (regS n)
  have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr (hf.rate_integrable hab)
  refine integrated_balance_decay hab hC (along M U) (rate M U) hi
    (fun x hx => hf.balance hx) (fun x hx => hf.nonneg hx) ?_
  rw [← ae_restrict_iff' measurableSet_Icc]
  filter_upwards [hf.regular_ae hab,ae_restrict_mem measurableSet_Icc] with t hr ht
  dsimp only [rate, along, M, U]
  rw [hf.diffusion_eq t ht]
  exact hs n t ht (hf.probability t ht) hr (hf.trace t ht)

theorem endpoints (h : MomentFlow ν) (hC : 0 < C) (ha : 0 ≤ a) (hab : a < b)
    (hs : Along C ν a b)
    {ρ σ : Space d → ℝ} (hf : Density ρ) (hg : Density σ)
    (he : ν a = densityMeasure ρ) (he' : ν b = densityMeasure σ) :
    closedD σ ≤ extendedDecayProfile C (b-a) (closedD ρ) := by
  have hd := h.dim
  have hf₀ : Standard (densityMeasure ρ) := he ▸ h.normal a ha
  have hg₀ : Standard (densityMeasure σ) := he' ▸ h.normal b (ha.trans hab.le)
  have hn (n : ℕ) : 0 ≤ regProd ρ n := by
    rw [regProd,← he]; exact h.smoothed_nonneg (rescaling_reg n) ha
  have hdec (n : ℕ) : regProd σ n ≤ decayProfile C (b-a) (regProd ρ n) := by
    rw [regProd,regProd,← he,← he']
    exact on_interval h hC ha hab.le hs n
  have ht := regProd_lsc hg hd hg₀ (hg.root_limit hg₀)
    (fun n => hg₀.prepared_mix _ (rescaling_reg n).2.1)
  by_cases hi : closedD ρ = ⊤
  · exact remove_smoothing_infinite_start hC (sub_pos.mpr hab) _ hi _ _ hn hdec _ ht
  exact remove_smoothing_finite_start hC (sub_pos.mpr hab).le _ hi _ _
    hdec (hf.regProd_limit hf₀ hd hi) _ ht

theorem normalized (hs : Static d C) (hC : 0 < C) (h : DensitySolution f)
    (h₀ : Standard (densityPath f 0)) (ha : 0 ≤ a) (hab : a < b) :
    closedD (f b) ≤ extendedDecayProfile C (b-a) (closedD (f a)) :=
  endpoints (h.weakEq.momentFlow h₀) hC ha hab (fun _ _ _ => @hs _)
    (h.slices _ ha) (h.slices _ (ha.trans hab.le)) rfl rfl

def Comparison (C : ℝ) (f : ℝ → Space d → ℝ) : Prop :=
  ∀ {a b : ℝ}, 0 ≤ a → a ≤ b →
    perMass (initialMass f) (f b) ≤ extendedDecayProfile
      C (initialMass f*(b-a)) (perMass (initialMass f) (f a))

theorem density (hs : Static d C) (hC : 0 < C) (h : DensitySolution f) :
    Comparison C f := by
  intro a b ha hab
  rcases hab.eq_or_lt with he|hp
  · subst b
    rw [sub_self,mul_zero,extended_zero]
  obtain ⟨P,hP,h₀⟩ := h.normalize
  have hm : 0 < initialMass f := h.positive
  have he := normalized hs hC hP h₀ (mul_nonneg hm.le ha) (mul_lt_mul_of_pos_left hp hm)
  rw [h.at_scaled_time P ha,h.at_scaled_time P (ha.trans hp.le),← mul_sub] at he
  rw [perMass_eq _ hm,perMass_eq _ hm]
  exact he

theorem weak_solution (hs : Static d C) (hC : 0 < C) (h : JQHL.Solution f)
    (hm : 0 < ∫ v, f 0 v) : Comparison C f := by
  intro a b ha hab
  have he := density hs hC (h.asDensity hm) ha hab
  have eq (t : ℝ) (ht : 0 ≤ t) : JQHL.positivePart f t =ᵐ[volume] f t := (h.slices t ht).ae
  have hm' : initialMass (JQHL.positivePart f) = initialMass f := by
    rw [initialMass,initialMass,densityMeasure_congr (eq 0 le_rfl)]
  unfold perMass at he ⊢
  rwa [hm',closedD_congr (eq a ha),closedD_congr (eq b (ha.trans hab))] at he

theorem upper {t : ℝ} (hs : Static d C) (hC : 0 < C) (ht : 0 < t) :
    scaledSupremum d t ≤ C := by
  have hp := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by linarith : 0 < 2*t))
  have hu : supremumD d t ≤ ENNReal.ofReal (C / (Real.exp (2*t)-1)) := by
    refine iSup_le fun g => iSup_le fun hg => ?_
    have he := density hs hC hg.toDensitySolution le_rfl ht.le
    rw [hg.unit,one_mul,sub_zero] at he
    simp only [perMass,ENNReal.ofReal_one,one_pow,div_one] at he
    exact he.trans (extended_cap hC ht _)
  have hu' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hu
  rw [ENNReal.toReal_ofReal (by positivity)] at hu'
  rw [scaledSupremum,JQHL.supremum_eq d ht.le,mul_comm]
  exact (le_div_iff₀ hp).mp hu'

/-- A necessary bound on the denominator, even allowing only smooth data. -/
theorem obstruction (hd : 2 ≤ d) (hu : ∀ t : ℝ, 0 < t → scaledSupremum d t ≤ C) :
    (d:ℝ)+1 ≤ C := by
  have h := supremum_bounds hd
  have hi : ∀ᶠ t in 𝓝[>] (0:ℝ), scaledSupremum d t ≤ C :=
    (eventually_mem_set.mpr self_mem_nhdsWithin).mono (fun t ht => hu t ht)
  have hl : IsBoundedUnder (· ≥ ·) (𝓝[>] (0:ℝ)) (scaledSupremum d) :=
    ⟨d,show ∀ᶠ t in 𝓝[>] (0:ℝ), (d:ℝ) ≤ scaledSupremum d t from
      (eventually_mem_set.mpr self_mem_nhdsWithin).mono (fun t ht => (h.bounds t ht).1)⟩
  refine h.short_time.trans (liminf_le_of_le hl ?_)
  intro z hz
  obtain ⟨_,h₁,h₂⟩ := (hz.and hi).exists
  exact h₁.trans h₂

theorem necessary (hd : 2 ≤ d) (hs : Static d C) (hC : 0 < C) :
    (d:ℝ)+1 ≤ C :=
  obstruction hd fun _ ht => upper hs hC ht

end Improved
end
end Landau.Velocity
