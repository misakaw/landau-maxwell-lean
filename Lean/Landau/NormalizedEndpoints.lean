module

public import Landau.Recovery

@[expose] public section

/-!
# Passing from the regularized decay bounds to the two closed endpoints

The time equation is on measures. Densities are needed only at the
endpoints for this step. The two approximation lemmas are spatial.
-/

namespace Landau.Velocity
open MeasureTheory Set Filter Topology Dynamics
open scoped ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

variable {d : ℕ} {ρ : Space d → ℝ} {ν : Curve d} {a b : ℝ}

def densityPath (f : ℝ → Space d → ℝ) : Curve d := fun t => densityMeasure (f t)

/-- Compact-test formulation, locally bounded second moment and nonnegative slices.
We do not need any additional hypothesis about joint measurability of representatives. -/
structure DensitySolution (f : ℝ → Space d → ℝ) : Prop where
  slices : ∀ t, 0 ≤ t → Density (f t)
  weakEq : Weak (densityPath f)
  positive : 0 < mass (densityMeasure (f 0))

def BoundsAt (ρ : Space d → ℝ) := ∀ G, WeakGradient (sqrtDensity ρ) G →
    (∀ c, MemLp (fieldComponent G c) 2 volume) →
      ∀ n, ChannelBounds ρ G (regR n) (regS n)

theorem closedD_reg_tendsto (hs : Standard (densityMeasure ρ))
    (hf : Tendsto (fun n => closedF (regDensity ρ n)) atTop (𝓝 (closedF ρ))) :
    Tendsto (fun n => closedD (regDensity ρ n)) atTop (𝓝 (closedD ρ)) := by
  rw [closedD_of_standard hs]
  simp_rw [fun n => closedD_of_standard (hs.reg_standard n)]
  exact (ENNReal.tendsto_sub (.inr ENNReal.ofReal_ne_top)).comp
    (hf.prodMk_nhds tendsto_const_nhds)

theorem regProd_lsc (h : Density ρ) (hd : 2 ≤ d) (hs : Standard (densityMeasure ρ))
    (hr : RootLimit h hs)
    (hp : ∀ n, Prepared (logMix (densityMeasure ρ) (regR n) (regS n))) :
    closedD ρ ≤ liminf (fun n => ENNReal.ofReal (regProd ρ n)) atTop := by
  have he := closedD_lsc_of_F hs hs.reg_standard (reg_lsc hd h hs hr)
  unfold regDensity at he
  simp_rw [fun n => hs.closedD_mix hd (rescaling_reg n) (hp n)] at he
  exact he

theorem regProd_tendsto (h : Density ρ) (hd : 2 ≤ d) (hs : Standard (densityMeasure ρ))
    (hr : RootLimit h hs) (hb : BoundsAt ρ)
    (hp : ∀ n, Prepared (logMix (densityMeasure ρ) (regR n) (regS n)))
    (hn : ∀ n, 0 ≤ regProd ρ n) (hf : closedD ρ ≠ ⊤) :
    Tendsto (regProd ρ) atTop (𝓝 (closedD ρ).toReal) := by
  have he := closedD_reg_tendsto hs (closedF_reg_tendsto h hd hs hr hp hb)
  unfold regDensity at he
  simp_rw [fun n => hs.closedD_mix hd (rescaling_reg n) (hp n)] at he
  refine ((ENNReal.tendsto_toReal hf).comp he).congr fun n => ?_
  exact ENNReal.toReal_ofReal (hn n)

theorem closedF_lower_bound (h : Density ρ) (hd : 2 ≤ d) (hs : Standard (densityMeasure ρ))
    (hr : RootLimit h hs) (hb : BoundsAt ρ)
    (hp : ∀ n, Prepared (logMix (densityMeasure ρ) (regR n) (regS n)))
    (hn : ∀ n, 0 ≤ regProd ρ n) :
    ENNReal.ofReal d ≤ closedF ρ := by
  refine ge_of_tendsto' (closedF_reg_tendsto h hd hs hr hp hb) fun n => ?_
  rw [regDensity,hs.closedF_mix hd (rescaling_reg n) (hp n)]
  exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left (hn n))

theorem extended_zero (C : ℝ) (x : ℝ≥0∞) : extendedDecayProfile C 0 x = x := by
  by_cases ht : x = ⊤
  · rw [ht,extendedDecayProfile_top_zero]
  simp [extendedDecayProfile,decayProfile,ht,ENNReal.ofReal_toReal]

theorem MomentFlow.endpoint_decay (h : MomentFlow ν) (hS : StaticEstimate d)
    (ha : 0 ≤ a) (hab : a < b)
    {f g : Space d → ℝ} (hf : Density f) (hg : Density g)
    (he : ν a = densityMeasure f) (he' : ν b = densityMeasure g)
    (hr : ∀ ρ : Space d → ℝ, ∀ hρ : Density ρ, ∀ hs : Standard (densityMeasure ρ), RootLimit hρ hs)
    (hc : ∀ ρ : Space d → ℝ, Density ρ → Standard (densityMeasure ρ) → BoundsAt ρ) :
    closedD g ≤ extendedDecayProfile (128*(d:ℝ)) (b-a) (closedD f) := by
  have hb := ha.trans hab.le
  have hd := h.dim
  have hC : 0 < 128*(d:ℝ) := by
    have : 0 < d := by omega
    positivity
  have hn₁ : Standard (densityMeasure f) := he ▸ h.normal a ha
  have hn₂ : Standard (densityMeasure g) := he' ▸ h.normal b hb
  have hp₁ (n : ℕ) : Prepared (logMix (densityMeasure f) (regR n) (regS n)) := by
    rw [← he]; exact h.prepared (regR n) (rescaling_reg n).2.1 ha
  have hp₂ (n : ℕ) : Prepared (logMix (densityMeasure g) (regR n) (regS n)) := by
    rw [← he']; exact h.prepared (regR n) (rescaling_reg n).2.1 hb
  have hn (n : ℕ) : 0 ≤ regProd f n := by
    rw [regProd,← he]; exact h.smoothed_nonneg (rescaling_reg n) ha
  have hdec (n : ℕ) : regProd g n ≤ decayProfile (128*(d:ℝ)) (b-a) (regProd f n) := by
    rw [regProd,regProd,← he,← he']
    exact h.smoothed_decay (rescaling_reg n) hS ha hab.le
  have ht := regProd_lsc hg hd hn₂ (hr _ hg hn₂) hp₂
  by_cases hi : closedD f = ⊤
  · exact remove_smoothing_infinite_start hC (sub_pos.mpr hab) _ hi _ _ hn hdec _ ht
  · have hs := regProd_tendsto hf hd hn₁ (hr _ hf hn₁) (hc _ hf hn₁) hp₁ hn hi
    exact remove_smoothing_finite_start hC (sub_pos.mpr hab).le _ hi _ _ hdec hs _ ht

end
end Landau.Velocity
