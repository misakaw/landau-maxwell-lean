module

public import Landau.EntropyBalance
public import Landau.SobolevCutoff
public import Landau.WalkMove
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Log.Monotone

@[expose] public section

/-!
# Entropy continuity under local convergence and uniform moment bounds

This file develops the endpoint argument used with Gaussian regularizations.
The control assumptions are a uniform power bound and a uniform second
moment.  The latter rules out entropy escaping through diffuse tails.
-/

namespace Landau.Velocity

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000

variable {d : ℕ}

def entropyIntegrand (f : Space d → ℝ) (x : Space d) := f x * Real.log (f x)

/-- A density with a common power bound and second moment bound. -/
structure EntropyControl (f : Space d → ℝ) (p C M : ℝ) : Prop where
  integrable_density : Integrable f
  nonneg : ∀ x, 0 ≤ f x
  power : PowerControl f p C
  second_moment : Integrable (fun x => r2 x * f x)
  second_moment_bound : (∫ x, r2 x * f x) ≤ M

theorem log_le_rpow_div {x p : ℝ} (hx : 1 ≤ x) (hp : 1 < p) :
    Real.log x ≤ x ^ (p-1) / (p-1) := by
  have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have ha : 0 < p-1 := by linarith
  have hy : 0 ≤ x ^ (p-1) := Real.rpow_nonneg (le_trans zero_le_one hx) _
  have hlog := Real.log_le_self hy
  rw [Real.log_rpow hxpos (p-1)] at hlog
  rw [le_div_iff₀ ha]
  nlinarith [hlog]

theorem entropy_large_bound {x p : ℝ} (hx : 1 ≤ x) (hp : 1 < p) :
    x * Real.log x ≤ (p-1)⁻¹ * x ^ p := by
  have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have ha : 0 < p-1 := by linarith
  have hlog := log_le_rpow_div hx hp
  have hx0 : 0 ≤ x := le_trans zero_le_one hx
  have hm := mul_le_mul_of_nonneg_left hlog hx0
  have hpow : x * (x ^ (p-1)) = x ^ p := by
    calc
      x * x ^ (p-1) = x ^ (1:ℝ) * x ^ (p-1) := by simp
      _ = x ^ (1 + (p-1)) := (Real.rpow_add hxpos _ _).symm
      _ = x ^ p := by congr 1; ring_nf
  calc
    x * Real.log x ≤ x * (x ^ (p-1) / (p-1)) := by nlinarith [hm]
    _ = (p-1)⁻¹ * x ^ p := by
      calc
        x * (x ^ (p-1) / (p-1)) = (x * x ^ (p-1)) / (p-1) := by ring
        _ = x ^ p / (p-1) := congrArg (fun z : ℝ => z/(p-1)) hpow
        _ = (p-1)⁻¹ * x ^ p := by field_simp [ne_of_gt ha]

private theorem entropy_neg_bound {x A : ℝ} (hx : 0 < x) :
    -(x * Real.log x) ≤ A*x + Real.exp (-A-1) := by
  have he := Real.add_one_le_exp (-Real.log x - A - 1)
  have hm := mul_le_mul_of_nonneg_left he hx.le
  have hexp : x * Real.exp (-Real.log x - A - 1) = Real.exp (-A-1) := by
    rw [show -Real.log x - A - 1 = -Real.log x + (-A-1) by ring,
      Real.exp_add, Real.exp_neg, Real.exp_log hx]
    field_simp
  calc
    -(x * Real.log x) = x * (-Real.log x - A - 1 + 1) + A*x := by ring
    _ ≤ x * Real.exp (-Real.log x - A - 1) + A*x := by nlinarith [hm]
    _ = A*x + Real.exp (-A-1) := by rw [hexp]; ring

theorem entropy_abs_control {x p A : ℝ} (hx : 0 ≤ x) (hp : 1 < p) (hA : 0 ≤ A) :
    |x * Real.log x| ≤ (p-1)⁻¹ * x^p + A*x + Real.exp (-A-1) := by
  by_cases hx0 : x = 0
  · simp [hx0]
    positivity
  have hxpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
  by_cases hlarge : 1 ≤ x
  · have hφ : 0 ≤ x * Real.log x := mul_nonneg hx (Real.log_nonneg hlarge)
    rw [abs_of_nonneg hφ]
    have hb := entropy_large_bound hlarge hp
    have hrest : 0 ≤ A*x + Real.exp (-A-1) := by positivity
    linarith
  · have hxle : x ≤ 1 := le_of_lt (lt_of_not_ge hlarge)
    have hlog : Real.log x ≤ 0 := Real.log_nonpos hx hxle
    have hφ : x * Real.log x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hx hlog
    rw [abs_of_nonpos hφ]
    have hb := entropy_neg_bound (A := A) hxpos
    have hpow : 0 ≤ (p-1)⁻¹ * x^p := by positivity
    linarith

theorem EntropyControl.integrable_entropy {f : Space d → ℝ} {p C M : ℝ}
    (h : EntropyControl f p C M) (hp : 1 < p) : Integrable (entropyIntegrand f) := by
  have hgauss : Integrable (fun x : Space d => Real.exp (-r2 x - 1)) :=
    (entropy_tail_gauss_term (d := d)).integrable
  have hdom : Integrable (fun x : Space d =>
      (p-1)⁻¹ * f x^p + r2 x * f x + Real.exp (-r2 x - 1)) :=
    ((h.power.integrable.const_mul (p-1)⁻¹).add h.second_moment).add hgauss
  have hmeas : AEStronglyMeasurable (entropyIntegrand f) :=
    Real.continuous_mul_log.comp_aestronglyMeasurable h.integrable_density.aestronglyMeasurable
  have hbound : ∀ᵐ x ∂volume,
      ‖entropyIntegrand f x‖ ≤
        (p-1)⁻¹ * f x^p + r2 x * f x + Real.exp (-r2 x - 1) := by
    filter_upwards with x
    change |f x * Real.log (f x)| ≤ _
    simpa [Real.norm_eq_abs] using entropy_abs_control (h.nonneg x) hp (r2_nonneg x)
  exact hdom.mono' hmeas hbound

def entropyGaussian (c : ℝ) (x : Space d) := Real.exp (-r2 x / c - 1)

theorem entropyGaussian_integrable {c : ℝ} (hc : 0 < c) :
    Integrable (entropyGaussian (d := d) c) := by
  have hg : Integrable (fun x : Space d => Real.exp (-(c⁻¹)*r2 x)) :=
    integrable_radial_exp d (inv_pos.mpr hc)
  have heq : entropyGaussian (d := d) c =
      fun x => Real.exp (-1) * Real.exp (-(c⁻¹)*r2 x) := by
    funext x
    rw [entropyGaussian, show -r2 x / c - 1 = -1 + (-(c⁻¹)*r2 x) by
      field_simp [ne_of_gt hc]; ring, Real.exp_add]
  rw [heq]
  exact hg.const_mul _

theorem entropyGaussian_tail_tendsto {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => ∫ x in (Metric.closedBall (0 : Space d) n)ᶜ,
      entropyGaussian c x) atTop (𝓝 0) := by
  have hG := entropyGaussian_integrable (d := d) hc
  have hcover : AECover volume atTop
      (fun n : ℕ => Metric.closedBall (0 : Space d) (n:ℝ)) :=
    aecover_closedBall (μ := volume) (x := (0 : Space d))
      (r := fun n : ℕ => (n:ℝ))
      (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)
  have hball : Tendsto (fun n : ℕ =>
      ∫ x in Metric.closedBall (0 : Space d) n, entropyGaussian c x) atTop
      (𝓝 (∫ x, entropyGaussian c x)) := hcover.integral_tendsto_of_countably_generated hG
  have hsplit (n : ℕ) := integral_add_compl (Metric.isClosed_closedBall.measurableSet)
    hG (s := Metric.closedBall (0 : Space d) n)
  have heq : (fun n : ℕ => ∫ x in (Metric.closedBall (0 : Space d) n)ᶜ,
      entropyGaussian c x) =
      fun n : ℕ => (∫ x : Space d, entropyGaussian c x) -
        ∫ x : Space d in Metric.closedBall (0 : Space d) n, entropyGaussian c x := by
    funext n
    linarith [hsplit n]
  rw [heq]
  have hconst : Tendsto (fun _ : ℕ => ∫ x : Space d, entropyGaussian c x) atTop
      (𝓝 (∫ x : Space d, entropyGaussian c x)) := tendsto_const_nhds
  simpa using hconst.sub hball

theorem entropy_log_rpow_ratio_tendsto {a : ℝ} (ha : 0 < a) :
    Tendsto (fun x : ℝ => Real.log x / x^a) atTop (𝓝 0) := by
  have hlittle : (fun x : ℝ => Real.log (x^a)) =o[atTop] (fun x => x^a) :=
    Real.isLittleO_log_id_atTop.comp_tendsto (tendsto_rpow_atTop ha)
  have h₀ : Tendsto (fun x : ℝ => Real.log (x^a) / x^a) atTop (𝓝 0) :=
    hlittle.tendsto_div_nhds_zero
  have h₁ : Tendsto (fun x : ℝ => Real.log (x^a) / x^a) atTop (𝓝 0) := h₀
  have h₂ : Tendsto (fun x : ℝ => a⁻¹ * (Real.log (x^a) / x^a)) atTop (𝓝 0) := by
    have hc : Tendsto (fun _ : ℝ => a⁻¹) atTop (𝓝 a⁻¹) := tendsto_const_nhds
    simpa using hc.mul h₁
  have heq : (fun x : ℝ => Real.log x / x^a) =ᶠ[atTop]
      fun x => a⁻¹ * (Real.log (x^a) / x^a) := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    rw [Real.log_rpow hx]
    field_simp
  exact h₂.congr' heq.symm

theorem EntropyControl.tail_power_le {f : Space d → ℝ} {p C M : ℝ}
    (h : EntropyControl f p C M) (N : ℕ) :
    (∫ x in (Metric.closedBall (0 : Space d) N)ᶜ, f x^p) ≤ C := by
  let T : Set (Space d) := (Metric.closedBall (0 : Space d) N)ᶜ
  have hT : MeasurableSet T := Metric.isClosed_closedBall.measurableSet.compl
  have hfT : Integrable (T.indicator (fun x => f x^p)) := h.power.integrable.indicator hT
  have hle := integral_mono_ae hfT h.power.integrable (ae_of_all _ fun x => by
    by_cases hx : x ∈ T
    · simp [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx]
      exact Real.rpow_nonneg (h.nonneg x) _)
  rw [integral_indicator hT] at hle
  exact hle.trans h.power.bound

theorem EntropyControl.tail_mass_le {f : Space d → ℝ} {p C M : ℝ}
    (h : EntropyControl f p C M) {N : ℕ} (hN : 0 < N) :
    (∫ x in (Metric.closedBall (0 : Space d) N)ᶜ, f x) ≤ ((N:ℝ)^2)⁻¹ * M := by
  let T : Set (Space d) := (Metric.closedBall (0 : Space d) N)ᶜ
  have hT : MeasurableSet T := Metric.isClosed_closedBall.measurableSet.compl
  have hdist : ∀ x ∈ T, (N:ℝ)^2 ≤ r2 x := by
    intro x hx
    have hnx : (N:ℝ) < ‖x‖ := by
      have : x ∉ Metric.closedBall (0 : Space d) N := hx
      simpa [Metric.mem_closedBall, dist_zero_right] using this
    have hr := Walk.norm_sq x
    nlinarith [sq_nonneg (‖x‖ - (N:ℝ))]
  have htailF : Integrable (T.indicator f) := h.integrable_density.indicator hT
  have hNpos : 0 < (N:ℝ)^2 := pow_pos (by exact_mod_cast hN) _
  have hpoint : ∀ x, T.indicator f x ≤ ((N:ℝ)^2)⁻¹ * (r2 x * f x) := by
    intro x
    by_cases hx : x ∈ T
    · rw [Set.indicator_of_mem hx]
      have hdistx := hdist x hx
      calc
        f x = ((N:ℝ)^2)⁻¹ * ((N:ℝ)^2 * f x) := by field_simp [ne_of_gt hNpos]
        _ ≤ ((N:ℝ)^2)⁻¹ * (r2 x * f x) := by
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hdistx (h.nonneg x))
            (inv_nonneg.mpr hNpos.le)
    · have hzero : T.indicator f x = 0 := by simp [Set.indicator, hx]
      rw [hzero]
      exact mul_nonneg (inv_nonneg.mpr hNpos.le)
        (mul_nonneg (r2_nonneg x) (h.nonneg x))
  have hle := integral_mono_ae htailF (h.second_moment.const_mul ((N:ℝ)^2)⁻¹)
    (ae_of_all _ hpoint)
  rw [integral_indicator hT, integral_const_mul] at hle
  exact hle.trans (mul_le_mul_of_nonneg_left h.second_moment_bound
    (inv_nonneg.mpr hNpos.le))

theorem EntropyControl.tail_second_moment_le {f : Space d → ℝ} {p C M : ℝ}
    (h : EntropyControl f p C M) (N : ℕ) :
    (∫ x in (Metric.closedBall (0 : Space d) N)ᶜ, r2 x*f x) ≤ M := by
  let T : Set (Space d) := (Metric.closedBall (0 : Space d) N)ᶜ
  have hT : MeasurableSet T := Metric.isClosed_closedBall.measurableSet.compl
  have htail : Integrable (T.indicator (fun x => r2 x*f x)) := h.second_moment.indicator hT
  have hle := integral_mono_ae htail h.second_moment (ae_of_all _ fun x => by
    by_cases hx : x ∈ T
    · simp [Set.indicator_of_mem hx]
    · have hz : 0 ≤ r2 x*f x := mul_nonneg (r2_nonneg x) (h.nonneg x)
      simp [Set.indicator, hx, hz])
  rw [integral_indicator hT] at hle
  exact hle.trans h.second_moment_bound

theorem entropy_abs_spatial_bound {x p K A : ℝ} (hx : 0 ≤ x) (hp : 1 < p)
    (hK : Real.exp ((p-1)⁻¹) ≤ K) (hA : 0 ≤ A) :
    |x * Real.log x| ≤ (Real.log K / K^(p-1)) * x^p +
      Real.log K * x + A*x + Real.exp (-A - 1) := by
  have hKpos : 0 < K := lt_of_lt_of_le (Real.exp_pos _) hK
  have hKone : 1 ≤ K := by
    have he : 1 ≤ Real.exp ((p-1)⁻¹) := by
      apply Real.one_le_exp_iff.mpr
      positivity
    exact he.trans hK
  by_cases hx0 : x = 0
  · simp [hx0]
    have hp0 : 0 < p := by linarith
    simp [Real.zero_rpow hp0.ne']
    positivity
  have hxpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
  by_cases hsmall : x ≤ 1
  · have hlog : Real.log x ≤ 0 := Real.log_nonpos hx hsmall
    have hφ : x * Real.log x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hx hlog
    rw [abs_of_nonpos hφ]
    have hneg := entropy_neg_bound (A := A) hxpos
    have hlogK : 0 ≤ Real.log K := Real.log_nonneg hKone
    have hpow : 0 ≤ x^p := Real.rpow_nonneg hx p
    have hrest : 0 ≤ (Real.log K / K^(p-1))*x^p + Real.log K*x := by positivity
    linarith
  by_cases hbelow : x ≤ K
  · have hxle : 1 < x := lt_of_not_ge hsmall
    have hlog : Real.log x ≤ Real.log K := Real.log_le_log hxpos hbelow
    have hφ : 0 ≤ x*Real.log x := mul_nonneg hx (Real.log_nonneg (le_of_lt hxle))
    rw [abs_of_nonneg hφ]
    have hlogK : 0 ≤ Real.log K := Real.log_nonneg hKone
    have hbase : x*Real.log x ≤ Real.log K*x := by nlinarith [mul_le_mul_of_nonneg_right hlog hx]
    have hrest : 0 ≤ (Real.log K / K^(p-1))*x^p + A*x + Real.exp (-A-1) := by positivity
    linarith
  · have hKx : K < x := lt_of_not_ge hbelow
    have ha : 0 < p-1 := by linarith
    have hkThreshold : K ∈ Set.Ici (Real.exp ((p-1)⁻¹)) := hK
    have hxThreshold : x ∈ Set.Ici (Real.exp ((p-1)⁻¹)) := le_trans hK (le_of_lt hKx)
    have hratio := (Real.log_div_self_rpow_antitoneOn ha) hkThreshold hxThreshold (le_of_lt hKx)
    have hlogK : 0 ≤ Real.log K := Real.log_nonneg hKone
    have hpowadd : x ^ p = x * x^(p-1) := by
      calc
        x ^ p = x^(1+(p-1)) := by congr 1; ring_nf
        _ = x^1*x^(p-1) := Real.rpow_add hxpos 1 (p-1)
        _ = x*x^(p-1) := by simp
    have hbase : x*Real.log x ≤ (Real.log K/K^(p-1))*x^p := by
      calc
        x*Real.log x = x^p*(Real.log x/x^(p-1)) := by
          rw [hpowadd]
          field_simp [ne_of_gt (Real.rpow_pos_of_pos hxpos (p-1))]
        _ ≤ x^p*(Real.log K/K^(p-1)) :=
          mul_le_mul_of_nonneg_left hratio (Real.rpow_nonneg hx p)
        _ = (Real.log K/K^(p-1))*x^p := by ring
    have hxone : 1 ≤ x := hKone.trans (le_of_lt hKx)
    have hφ : 0 ≤ x*Real.log x := mul_nonneg hx (Real.log_nonneg hxone)
    rw [abs_of_nonneg hφ]
    have hrest : 0 ≤ Real.log K*x + A*x + Real.exp (-A-1) := by positivity
    linarith

theorem EntropyControl.tail_entropy_le {f : Space d → ℝ} {p C M K c : ℝ}
    (h : EntropyControl f p C M) (hp : 1 < p) (hc : 0 < c)
    (hK : Real.exp ((p-1)⁻¹) ≤ K) {N : ℕ} (hN : 0 < N) :
    (∫ x in (Metric.closedBall (0 : Space d) N)ᶜ, |entropyIntegrand f x|) ≤
      (Real.log K / K^(p-1))*C + Real.log K * (((N:ℝ)^2)⁻¹*M) + c⁻¹*M +
        ∫ x in (Metric.closedBall (0 : Space d) N)ᶜ, entropyGaussian c x := by
  let T : Set (Space d) := (Metric.closedBall (0 : Space d) N)ᶜ
  let A : ℝ := Real.log K / K^(p-1)
  have hT : MeasurableSet T := Metric.isClosed_closedBall.measurableSet.compl
  have hKpos : 0 < K := lt_of_lt_of_le (Real.exp_pos _) hK
  have hKone : 1 ≤ K := by
    have he : 1 ≤ Real.exp ((p-1)⁻¹) := by
      apply Real.one_le_exp_iff.mpr
      positivity
    exact he.trans hK
  have hA : 0 ≤ A := by
    dsimp [A]
    exact div_nonneg (Real.log_nonneg hKone) (Real.rpow_nonneg hKpos.le _)
  have hc' : 0 ≤ c⁻¹ := inv_nonneg.mpr hc.le
  have hG := entropyGaussian_integrable (d := d) hc
  have hpowT : Integrable (fun x => A*f x^p) (volume.restrict T) :=
    (h.power.integrable.const_mul A).restrict
  have hdenT : Integrable (fun x => Real.log K*f x) (volume.restrict T) :=
    (h.integrable_density.const_mul (Real.log K)).restrict
  have hmomT : Integrable (fun x => c⁻¹*(r2 x*f x)) (volume.restrict T) :=
    (h.second_moment.const_mul c⁻¹).restrict
  have hgaussT : Integrable (entropyGaussian c) (volume.restrict T) := hG.restrict
  have hRhsT : Integrable (fun x =>
      A*f x^p + Real.log K*f x + c⁻¹*(r2 x*f x) + entropyGaussian c x)
      (volume.restrict T) := ((hpowT.add hdenT).add hmomT).add hgaussT
  have hleftT : Integrable (fun x => |entropyIntegrand f x|) (volume.restrict T) :=
    (h.integrable_entropy hp).norm.restrict
  have hpoint : ∀ x, |entropyIntegrand f x| ≤
      A*f x^p + Real.log K*f x + c⁻¹*(r2 x*f x) + entropyGaussian c x := by
    intro x
    have hscalar := entropy_abs_spatial_bound (h.nonneg x) hp hK
      (div_nonneg (r2_nonneg x) hc.le)
    calc
      |entropyIntegrand f x| ≤
          (Real.log K/K^(p-1))*f x^p + Real.log K*f x +
            (r2 x/c)*f x + Real.exp (-(r2 x/c)-1) := by
              simpa [entropyIntegrand, abs_mul] using hscalar
      _ = A*f x^p + Real.log K*f x + c⁻¹*(r2 x*f x) + entropyGaussian c x := by
            dsimp [A, entropyGaussian]
            ring_nf
  have hcmp := integral_mono_ae hleftT hRhsT (ae_of_all _ hpoint)
  have hsum : (∫ x in T, A*f x^p + Real.log K*f x + c⁻¹*(r2 x*f x) +
      entropyGaussian c x) =
      A*(∫ x in T, f x^p) + Real.log K*(∫ x in T, f x) +
        c⁻¹*(∫ x in T, r2 x*f x) + ∫ x in T, entropyGaussian c x := by
    have hsum1 : (∫ x, (((A*f x^p + Real.log K*f x) + c⁻¹*(r2 x*f x)) +
        entropyGaussian c x) ∂volume.restrict T) =
        (∫ x, ((A*f x^p + Real.log K*f x) + c⁻¹*(r2 x*f x)) ∂volume.restrict T) +
          ∫ x, entropyGaussian c x ∂volume.restrict T :=
      integral_add ((hpowT.add hdenT).add hmomT) hgaussT
    have hsum2 : (∫ x, ((A*f x^p + Real.log K*f x) + c⁻¹*(r2 x*f x))
        ∂volume.restrict T) =
        (∫ x, A*f x^p + Real.log K*f x ∂volume.restrict T) +
          ∫ x, c⁻¹*(r2 x*f x) ∂volume.restrict T :=
      integral_add (hpowT.add hdenT) hmomT
    have hsum3 : (∫ x, A*f x^p + Real.log K*f x ∂volume.restrict T) =
        (∫ x, A*f x^p ∂volume.restrict T) + ∫ x, Real.log K*f x ∂volume.restrict T :=
      integral_add hpowT hdenT
    have hmul1 : (∫ x, A*f x^p ∂volume.restrict T) = A*(∫ x, f x^p ∂volume.restrict T) :=
      integral_const_mul A (fun x => f x^p)
    have hmul2 : (∫ x, Real.log K*f x ∂volume.restrict T) =
        Real.log K*(∫ x, f x ∂volume.restrict T) := integral_const_mul (Real.log K) f
    have hmul3 : (∫ x, c⁻¹*(r2 x*f x) ∂volume.restrict T) =
        c⁻¹*(∫ x, r2 x*f x ∂volume.restrict T) :=
      integral_const_mul c⁻¹ (fun x => r2 x*f x)
    change (∫ x, (((A*f x^p + Real.log K*f x) + c⁻¹*(r2 x*f x)) +
        entropyGaussian c x) ∂volume.restrict T) = _
    rw [hsum1, hsum2, hsum3, hmul1, hmul2, hmul3]
  calc
    (∫ x in T, |entropyIntegrand f x|) ≤
        A*(∫ x in T, f x^p) + Real.log K*(∫ x in T, f x) +
          c⁻¹*(∫ x in T, r2 x*f x) + ∫ x in T, entropyGaussian c x := by
            rw [← hsum]
            exact hcmp
    _ ≤ A*C + Real.log K * (((N:ℝ)^2)⁻¹*M) + c⁻¹*M +
        ∫ x in T, entropyGaussian c x := by
      have h1 := mul_le_mul_of_nonneg_left (h.tail_power_le N) hA
      have h2 := mul_le_mul_of_nonneg_left (h.tail_mass_le hN) (Real.log_nonneg hKone)
      have h3 := mul_le_mul_of_nonneg_left (h.tail_second_moment_le N) hc'
      dsimp [A] at h1 ⊢
      linarith

def entropyClipArg (K x : ℝ) := min (max x 0) K

def clippedEntropy (K x : ℝ) := entropyClipArg K x * Real.log (entropyClipArg K x)

/-- Above the clipping level, the entropy error is controlled by the power tail. -/
theorem entropy_clip_error_scalar {x p K : ℝ} (hx : 0 ≤ x) (hp : 1 < p)
    (hK : Real.exp ((p-1)⁻¹) ≤ K) :
    |x * Real.log x - clippedEntropy K x| ≤
      2 * (Real.log K / K^(p-1)) * x^p := by
  have hKpos : 0 < K := lt_of_lt_of_le (Real.exp_pos _) hK
  have hKone : 1 ≤ K := by
    have he : 1 ≤ Real.exp ((p-1)⁻¹) := by
      apply Real.one_le_exp_iff.mpr
      positivity
    exact he.trans hK
  by_cases hxK : x ≤ K
  · have hclip : entropyClipArg K x = x := by
      simp [entropyClipArg, max_eq_left hx, min_eq_left hxK]
    simp [clippedEntropy, hclip]
    have ha : 0 ≤ Real.log K / K^(p-1) :=
      div_nonneg (Real.log_nonneg hKone) (Real.rpow_nonneg hKpos.le _)
    exact mul_nonneg (mul_nonneg (by norm_num) ha) (Real.rpow_nonneg hx p)
  · have hKx : K < x := lt_of_not_ge hxK
    have hxpos : 0 < x := lt_of_lt_of_le hKpos (le_of_lt hKx)
    have ha : 0 < p-1 := by linarith
    have hclip : entropyClipArg K x = K := by
      simp [entropyClipArg, max_eq_left hx, min_eq_right (le_of_lt hKx)]
    have hratio := (Real.log_div_self_rpow_antitoneOn ha)
      (show K ∈ Set.Ici (Real.exp ((p-1)⁻¹)) from hK)
      (show x ∈ Set.Ici (Real.exp ((p-1)⁻¹)) from le_trans hK (le_of_lt hKx))
      (le_of_lt hKx)
    have hpowx : x^p = x*x^(p-1) := by
      calc
        x^p = x^(1+(p-1)) := by congr 1; ring_nf
        _ = x^1*x^(p-1) := Real.rpow_add hxpos 1 (p-1)
        _ = x*x^(p-1) := by simp
    have hpowK : K^p = K*K^(p-1) := by
      calc
        K^p = K^(1+(p-1)) := by congr 1; ring_nf
        _ = K^1*K^(p-1) := Real.rpow_add hKpos 1 (p-1)
        _ = K*K^(p-1) := by simp
    have hboundx : x*Real.log x ≤ (Real.log K/K^(p-1))*x^p := by
      calc
        x*Real.log x = x^p*(Real.log x/x^(p-1)) := by
          rw [hpowx]
          field_simp [ne_of_gt (Real.rpow_pos_of_pos hxpos (p-1))]
        _ ≤ x^p*(Real.log K/K^(p-1)) :=
          mul_le_mul_of_nonneg_left hratio (Real.rpow_nonneg hx p)
        _ = (Real.log K/K^(p-1))*x^p := by ring
    have hboundK : K*Real.log K = (Real.log K/K^(p-1))*K^p := by
      rw [hpowK]
      field_simp [ne_of_gt (Real.rpow_pos_of_pos hKpos (p-1))]
    have hpowmono : K^p ≤ x^p := Real.rpow_le_rpow hKpos.le (le_of_lt hKx) (by linarith)
    have hlogK : 0 ≤ Real.log K := Real.log_nonneg hKone
    have hxentropy : 0 ≤ x*Real.log x :=
      mul_nonneg hx (Real.log_nonneg (hKone.trans (le_of_lt hKx)))
    have hKentropy : 0 ≤ K*Real.log K := mul_nonneg hKpos.le hlogK
    change |x * Real.log x -
      (entropyClipArg K x * Real.log (entropyClipArg K x))| ≤ _
    rw [hclip, abs_sub_comm]
    have hratio_nonneg : 0 ≤ Real.log K/K^(p-1) :=
      div_nonneg hlogK (Real.rpow_nonneg hKpos.le _)
    calc
      |K * Real.log K - x * Real.log x| ≤
          |K * Real.log K| + |x * Real.log x| := abs_sub _ _
      _ = K * Real.log K + x * Real.log x := by
        rw [abs_of_nonneg hKentropy, abs_of_nonneg hxentropy]
      _ ≤ (Real.log K/K^(p-1))*x^p + (Real.log K/K^(p-1))*x^p := by
        have hKbound : K*Real.log K ≤ (Real.log K/K^(p-1))*x^p := by
          rw [hboundK]
          exact mul_le_mul_of_nonneg_left hpowmono hratio_nonneg
        linarith [hboundx, hKbound]
      _ = 2 * (Real.log K/K^(p-1))*x^p := by ring

theorem clippedEntropy_continuous (K : ℝ) : Continuous (clippedEntropy K) := by
  unfold clippedEntropy entropyClipArg
  fun_prop

theorem clippedEntropy_bound {K : ℝ} (hK : 0 ≤ K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x, ‖clippedEntropy K x‖ ≤ B := by
  let φ : ℝ → ℝ := fun x => x * Real.log x
  have hφ : Continuous fun x => |φ x| := Real.continuous_mul_log.abs
  have hne : (Set.Icc (0:ℝ) K).Nonempty := ⟨0,⟨le_rfl,hK⟩⟩
  have hc : IsCompact (Set.Icc (0:ℝ) K) := isCompact_Icc
  obtain ⟨z,hz,hmax⟩ := hc.exists_isMaxOn hne hφ.continuousOn
  refine ⟨|φ z|,abs_nonneg _,fun x => ?_⟩
  have hx0 : 0 ≤ entropyClipArg K x := by
    exact le_min (le_max_right x 0) hK
  have hxK : entropyClipArg K x ≤ K := min_le_right _ _
  have hmaxx : |φ (entropyClipArg K x)| ≤ |φ z| := hmax ⟨hx0,hxK⟩
  change ‖clippedEntropy K x‖ ≤ |φ z|
  rw [Real.norm_eq_abs]
  simpa [clippedEntropy,entropyClipArg,φ] using hmaxx

theorem EntropyControl.clipped_integrable_on_ball {f : Space d → ℝ} {p C M K : ℝ}
    (h : EntropyControl f p C M) (N : ℕ) (hK : 0 ≤ K) :
    Integrable (fun x => clippedEntropy K (f x))
      (volume.restrict (Metric.closedBall (0 : Space d) (N:ℝ))) := by
  let S : Set (Space d) := Metric.closedBall (0 : Space d) (N:ℝ)
  let μS : Measure (Space d) := volume.restrict S
  have : IsFiniteMeasure μS := by
    rw [show μS = volume.restrict (Metric.closedBall (0 : Space d) (N:ℝ)) from rfl,
      isFiniteMeasure_restrict]
    exact measure_closedBall_lt_top.ne
  obtain ⟨B,hB,hclipB⟩ := clippedEntropy_bound hK
  have hclipMeas : AEStronglyMeasurable (fun x => clippedEntropy K (f x)) μS :=
    (clippedEntropy_continuous K).comp_aestronglyMeasurable
      h.integrable_density.aestronglyMeasurable.restrict
  have hclipRange : ∀ᵐ x ∂μS,
      clippedEntropy K (f x) ∈ Set.Icc (-B) B := by
    filter_upwards with x
    have hb := hclipB (f x)
    rw [Real.norm_eq_abs] at hb
    exact abs_le.mp hb
  have hclipIntegrable : Integrable (fun x => clippedEntropy K (f x)) μS :=
    Integrable.of_mem_Icc (-B) B hclipMeas.aemeasurable hclipRange
  simpa [μS,S] using hclipIntegrable

/-- The clipping error on a ball is bounded by the global power control. -/
theorem EntropyControl.ball_clip_error {f : Space d → ℝ} {p C M K : ℝ}
    (h : EntropyControl f p C M) (hp : 1 < p)
    (hK : Real.exp ((p-1)⁻¹) ≤ K) (N : ℕ) :
    (∫ x in Metric.closedBall (0 : Space d) (N:ℝ),
      |entropyIntegrand f x - clippedEntropy K (f x)|) ≤
      2 * (Real.log K / K^(p-1)) * C := by
  let S : Set (Space d) := Metric.closedBall (0 : Space d) (N:ℝ)
  let μS : Measure (Space d) := volume.restrict S
  have : IsFiniteMeasure μS := by
    rw [show μS = volume.restrict (Metric.closedBall (0 : Space d) (N:ℝ)) from rfl,
      isFiniteMeasure_restrict]
    exact measure_closedBall_lt_top.ne
  obtain ⟨B,hB,hclipB⟩ := clippedEntropy_bound (K := K) (le_of_lt (lt_of_lt_of_le (Real.exp_pos _) hK))
  have hKpos : 0 < K := lt_of_lt_of_le (Real.exp_pos _) hK
  have hKone : 1 ≤ K := by
    have he : 1 ≤ Real.exp ((p-1)⁻¹) := by
      apply Real.one_le_exp_iff.mpr
      positivity
    exact he.trans hK
  have hcoef : 0 ≤ 2 * (Real.log K / K^(p-1)) := by
    apply mul_nonneg (by norm_num)
    exact div_nonneg (Real.log_nonneg hKone) (Real.rpow_nonneg hKpos.le _)
  have hclipMeas : AEStronglyMeasurable (fun x => clippedEntropy K (f x)) μS :=
    (clippedEntropy_continuous K).comp_aestronglyMeasurable
      h.integrable_density.aestronglyMeasurable.restrict
  have hclipRange : ∀ᵐ x ∂μS,
      clippedEntropy K (f x) ∈ Set.Icc (-B) B := by
    filter_upwards with x
    have hb := hclipB (f x)
    rw [Real.norm_eq_abs] at hb
    exact abs_le.mp hb
  have hclipIntegrable : Integrable (fun x => clippedEntropy K (f x)) μS :=
    Integrable.of_mem_Icc (-B) B hclipMeas.aemeasurable hclipRange
  have hEntropyS : Integrable (entropyIntegrand f) μS :=
    (h.integrable_entropy hp).restrict
  have hErr : Integrable (fun x => entropyIntegrand f x - clippedEntropy K (f x)) μS :=
    hEntropyS.sub hclipIntegrable
  have hAbsErr : Integrable (fun x => |entropyIntegrand f x - clippedEntropy K (f x)|) μS :=
    hErr.norm
  have hpowS : Integrable (fun x => (2 * (Real.log K/K^(p-1))) * f x^p) μS :=
    (h.power.integrable.const_mul (2 * (Real.log K/K^(p-1)))).restrict
  have hpoint : ∀ᵐ x ∂μS,
      |entropyIntegrand f x - clippedEntropy K (f x)| ≤
        (2 * (Real.log K/K^(p-1))) * f x^p := by
    filter_upwards with x
    simpa [entropyIntegrand, mul_assoc, mul_left_comm, mul_comm] using
      entropy_clip_error_scalar (h.nonneg x) hp hK
  have hcmp := integral_mono_ae hAbsErr hpowS hpoint
  have hmul : (∫ x, (2 * (Real.log K/K^(p-1))) * f x^p ∂μS) =
      (2 * (Real.log K/K^(p-1))) * ∫ x, f x^p ∂μS :=
    integral_const_mul _ _
  have hpowBall : (∫ x in Metric.closedBall (0 : Space d) (N:ℝ), f x^p) ≤ C := by
    have hSmeas : MeasurableSet (Metric.closedBall (0 : Space d) (N:ℝ)) :=
      Metric.isClosed_closedBall.measurableSet
    have hpowInd : Integrable ((Metric.closedBall (0 : Space d) (N:ℝ)).indicator
        (fun x => f x^p)) := h.power.integrable.indicator hSmeas
    have hle := integral_mono_ae hpowInd h.power.integrable (ae_of_all _ fun x => by
      by_cases hx : x ∈ Metric.closedBall (0 : Space d) (N:ℝ)
      · simp [Set.indicator_of_mem hx]
      · rw [Set.indicator_of_notMem hx]
        exact Real.rpow_nonneg (h.nonneg x) _)
    rw [integral_indicator hSmeas] at hle
    exact hle.trans h.power.bound
  change (∫ x, |entropyIntegrand f x - clippedEntropy K (f x)| ∂μS) ≤ _
  calc
    (∫ x, |entropyIntegrand f x - clippedEntropy K (f x)| ∂μS) ≤
        ∫ x, (2 * (Real.log K/K^(p-1))) * f x^p ∂μS := hcmp
    _ = (2 * (Real.log K/K^(p-1))) * ∫ x, f x^p ∂μS := hmul
    _ ≤ (2 * (Real.log K/K^(p-1))) * C :=
      mul_le_mul_of_nonneg_left hpowBall hcoef

theorem clippedEntropy_local_tendsto {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {f : ι → Space d → ℝ} {f₀ : Space d → ℝ} {R K : ℝ} (hK : 0 ≤ K)
    (hf : ∀ᶠ i in l, Integrable (f i)) (hf₀ : Integrable f₀)
    (hlocal : Tendsto (fun i => ∫ x in Metric.closedBall (0 : Space d) R,
      |f i x - f₀ x|) l (𝓝 0)) :
    Tendsto (fun i => ∫ x in Metric.closedBall (0 : Space d) R,
      clippedEntropy K (f i x)) l
      (𝓝 (∫ x in Metric.closedBall (0 : Space d) R, clippedEntropy K (f₀ x))) := by
  let μR : Measure (Space d) := volume.restrict (Metric.closedBall (0 : Space d) R)
  have : IsFiniteMeasure μR := by
    rw [show μR = volume.restrict (Metric.closedBall (0 : Space d) R) from rfl,
      isFiniteMeasure_restrict]
    exact measure_closedBall_lt_top.ne
  obtain ⟨B,hB,hclipB⟩ := clippedEntropy_bound (K := K) hK
  have hclip := clippedEntropy_continuous K
  apply tendsto_of_seq_tendsto
  intro u hu
  have hlocalu : Tendsto (fun n : ℕ => ∫ x in Metric.closedBall (0 : Space d) R,
      |f (u n) x - f₀ x|) atTop (𝓝 0) := hlocal.comp hu
  have hfu : ∀ᶠ n : ℕ in atTop, Integrable (f (u n)) := hf.filter_mono hu
  have hLp : Tendsto (fun n : ℕ => eLpNorm (fun x => f (u n) x - f₀ x) 1 μR)
      atTop (𝓝 0) := by
    have heq : (fun n : ℕ => eLpNorm (fun x => f (u n) x - f₀ x) 1 μR) =ᶠ[atTop]
        (fun n => ENNReal.ofReal
          (∫ x in Metric.closedBall (0 : Space d) R, |f (u n) x-f₀ x|)) := by
      filter_upwards [hfu] with n hfn
      have hi : Integrable (fun x => f (u n) x-f₀ x) μR := hfn.sub hf₀ |>.restrict
      rw [eLpNorm_one_eq_lintegral_eNorm hi.aestronglyMeasurable,
        ← ofReal_integral_norm_eq_lintegral_eNorm hi]
      simp only [Real.norm_eq_abs]
      simp [μR]
    have hbase : Tendsto (fun n : ℕ => ENNReal.ofReal
        (∫ x in Metric.closedBall (0 : Space d) R, |f (u n) x-f₀ x|)) atTop (𝓝 0) := by
      simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hlocalu
    exact hbase.congr' heq.symm
  have hmeasure : TendstoInMeasure μR (fun n : ℕ => f (u n)) atTop f₀ :=
    tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero hLp
  let g : ℕ → ℝ := fun n => ∫ x, clippedEntropy K (f (u n) x) ∂μR
  have hg : Tendsto g atTop (𝓝 (∫ x, clippedEntropy K (f₀ x) ∂μR)) :=
    tendsto_of_subseq_tendsto (by
      intro ns hns
      have hmeasure' := hmeasure.comp hns
      obtain ⟨ms,hms,hxae⟩ := hmeasure'.exists_seq_tendsto_ae
      have hlim : ∀ᵐ x ∂μR, Tendsto
          (fun n => clippedEntropy K (f (u (ns (ms n))) x)) atTop
          (𝓝 (clippedEntropy K (f₀ x))) := by
        filter_upwards [hxae] with x hx
        exact hclip.continuousAt.tendsto.comp hx
      have hFmeas : ∀ᶠ n : ℕ in atTop,
          AEStronglyMeasurable (fun x => clippedEntropy K (f (u (ns (ms n))) x)) μR := by
        filter_upwards [hfu.filter_mono (hns.comp hms.tendsto_atTop)] with n hn
        exact hclip.comp_aestronglyMeasurable hn.restrict.aestronglyMeasurable
      have hbound : ∀ᶠ n : ℕ in atTop, ∀ᵐ x ∂μR,
          ‖clippedEntropy K (f (u (ns (ms n))) x)‖ ≤ B := by
        filter_upwards with n
        exact ae_of_all _ fun x => hclipB _
      have hDCT : Tendsto (fun n : ℕ =>
          ∫ x, clippedEntropy K (f (u (ns (ms n))) x) ∂μR) atTop
          (𝓝 (∫ x, clippedEntropy K (f₀ x) ∂μR)) :=
        tendsto_integral_filter_of_dominated_convergence (fun _ => B) hFmeas hbound
          (integrable_const B) hlim
      refine ⟨ms,?_⟩
      simpa [g] using hDCT)
  change Tendsto (fun n => ∫ x in Metric.closedBall (0 : Space d) R,
    clippedEntropy K (f (u n) x)) atTop
      (𝓝 (∫ x in Metric.closedBall (0 : Space d) R, clippedEntropy K (f₀ x)))
  exact hg

/-- Local L¹ convergence, a uniform `Lᵖ` bound, and a uniform second moment
give continuity of the full entropy integral. The controls may hold only
eventually along the filter. -/
theorem entropy_integral_tendsto_of_localL1 {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {f : ι → Space d → ℝ} {f₀ : Space d → ℝ}
    {p C M : ℝ} (hp : 1 < p)
    (h₀ : EntropyControl f₀ p C M)
    (hF : ∀ᶠ i in l, EntropyControl (f i) p C M)
    (hlocal : ∀ R : ℝ, 0 ≤ R →
      Tendsto (fun i => ∫ x in Metric.closedBall (0 : Space d) R,
        |f i x-f₀ x|) l (𝓝 0)) :
    Tendsto (fun i => ∫ x, entropyIntegrand (f i) x) l
      (𝓝 (∫ x, entropyIntegrand f₀ x)) := by
  have hfInt : ∀ᶠ i in l, Integrable (f i) := by
    filter_upwards [hF] with i hi
    exact hi.integrable_density
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have ha : 0 < p-1 := by linarith
  have hratio := entropy_log_rpow_ratio_tendsto ha
  have hscaled : Tendsto (fun K : ℝ => (Real.log K/K^(p-1))*C) atTop (𝓝 0) := by
    simpa using hratio.mul_const C
  have hKsmallEvent : ∀ᶠ K : ℝ in atTop,
      (Real.log K/K^(p-1))*C < ε/32 :=
    hscaled.eventually (Iio_mem_nhds (by positivity))
  have hKlargeEvent : ∀ᶠ K : ℝ in atTop, Real.exp ((p-1)⁻¹) ≤ K :=
    eventually_ge_atTop _
  obtain ⟨K,hKsmall,hKlarge⟩ := (hKsmallEvent.and hKlargeEvent).exists
  have hKpos : 0 < K := lt_of_lt_of_le (Real.exp_pos _) hKlarge
  have hKone : 1 ≤ K := by
    have he : 1 ≤ Real.exp ((p-1)⁻¹) := by
      apply Real.one_le_exp_iff.mpr
      positivity
    exact he.trans hKlarge
  have hlogK : 0 ≤ Real.log K := Real.log_nonneg hKone
  have hctend : Tendsto (fun c : ℝ => c⁻¹*M) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero.mul_const M
  have hcsmallEvent : ∀ᶠ c : ℝ in atTop, c⁻¹*M < ε/32 :=
    hctend.eventually (Iio_mem_nhds (by positivity))
  have hclargeEvent : ∀ᶠ c : ℝ in atTop, 0 < c := eventually_gt_atTop _
  obtain ⟨c,hcsmall,hcpos⟩ := (hcsmallEvent.and hclargeEvent).exists
  have hpowN : Tendsto (fun N : ℕ => (N:ℝ)^2) atTop atTop :=
    tendsto_atTop_mono' atTop
      ((eventually_ge_atTop (1:ℕ)).mono fun N hN => by
        have hN' : (1:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN
        have hn0 : 0 ≤ (N:ℝ) := by positivity
        nlinarith [mul_nonneg hn0 (sub_nonneg.mpr hN')])
      tendsto_natCast_atTop_atTop
  have hinvN : Tendsto (fun N : ℕ => ((N:ℝ)^2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hpowN
  have hNmom : Tendsto (fun N : ℕ => Real.log K*((N:ℝ)^2)⁻¹*M) atTop (𝓝 0) := by
    simpa [mul_assoc] using (tendsto_const_nhds.mul hinvN).mul_const M
  have hNsmallEvent : ∀ᶠ N : ℕ in atTop,
      Real.log K*((N:ℝ)^2)⁻¹*M < ε/32 :=
    hNmom.eventually (Iio_mem_nhds (by positivity))
  have hGsmallEvent : ∀ᶠ N : ℕ in atTop,
      (∫ x in (Metric.closedBall (0 : Space d) N)ᶜ, entropyGaussian c x) < ε/32 :=
    (entropyGaussian_tail_tendsto (d := d) hcpos).eventually
      (Iio_mem_nhds (by positivity))
  have hNposEvent : ∀ᶠ N : ℕ in atTop, 0 < N := eventually_gt_atTop _
  have hNall : ∀ᶠ N : ℕ in atTop,
      Real.log K*((N:ℝ)^2)⁻¹*M < ε/32 ∧
        (∫ x in (Metric.closedBall (0 : Space d) N)ᶜ, entropyGaussian c x) < ε/32 ∧
        0 < N := ((hNsmallEvent.and hGsmallEvent).and hNposEvent).mono
          (fun N hN => ⟨hN.1.1,hN.1.2,hN.2⟩)
  obtain ⟨N,hNall⟩ := hNall.exists
  rcases hNall with ⟨hNsmall,hGsmall,hNpos⟩
  have hNreal : 0 ≤ (N:ℝ) := by exact_mod_cast hNpos.le
  have hclipLimit := clippedEntropy_local_tendsto (K := K) (R := (N:ℝ))
    hKpos.le hfInt h₀.integrable_density (hlocal (N:ℝ) hNreal)
  have hclipEvent : ∀ᶠ i in l,
      |(∫ x in Metric.closedBall (0 : Space d) (N:ℝ), clippedEntropy K (f i x)) -
        (∫ x in Metric.closedBall (0 : Space d) (N:ℝ), clippedEntropy K (f₀ x))| < ε/2 := by
    have hevent := Metric.tendsto_nhds.mp hclipLimit (ε/2) (by positivity)
    filter_upwards [hevent] with i hi
    simpa [Real.dist_eq] using hi
  filter_upwards [hF,hclipEvent] with i hi hclipi
  let S : Set (Space d) := Metric.closedBall (0 : Space d) (N:ℝ)
  let T : Set (Space d) := Sᶜ
  have hEntI := hi.integrable_entropy hp
  have hEnt₀ := h₀.integrable_entropy hp
  have hclipI := hi.clipped_integrable_on_ball N hKpos.le
  have hclip₀ := h₀.clipped_integrable_on_ball N hKpos.le
  have hsplitI : (∫ x, entropyIntegrand (f i) x) =
      (∫ x in S, entropyIntegrand (f i) x) +
        (∫ x in T, entropyIntegrand (f i) x) := by
    simpa [T] using (integral_add_compl (Metric.isClosed_closedBall.measurableSet)
      hEntI (s := S)).symm
  have hsplit₀ : (∫ x, entropyIntegrand f₀ x) =
      (∫ x in S, entropyIntegrand f₀ x) + (∫ x in T, entropyIntegrand f₀ x) := by
    simpa [T] using (integral_add_compl (Metric.isClosed_closedBall.measurableSet)
      hEnt₀ (s := S)).symm
  have hballI : |(∫ x in S, entropyIntegrand (f i) x) -
      (∫ x in S, clippedEntropy K (f i x))| ≤ 2*(Real.log K/K^(p-1))*C := by
    rw [← integral_sub hEntI.restrict hclipI]
    exact (abs_integral_le_integral_abs (f := fun x =>
      entropyIntegrand (f i) x - clippedEntropy K (f i x))).trans
        (hi.ball_clip_error hp hKlarge N)
  have hball₀ : |(∫ x in S, entropyIntegrand f₀ x) -
      (∫ x in S, clippedEntropy K (f₀ x))| ≤ 2*(Real.log K/K^(p-1))*C := by
    rw [← integral_sub hEnt₀.restrict hclip₀]
    exact (abs_integral_le_integral_abs (f := fun x =>
      entropyIntegrand f₀ x - clippedEntropy K (f₀ x))).trans
        (h₀.ball_clip_error hp hKlarge N)
  have htailI : |∫ x in T, entropyIntegrand (f i) x| < ε/8 := by
    have htail := hi.tail_entropy_le hp hcpos hKlarge hNpos
    have hnorm : |∫ x, entropyIntegrand (f i) x ∂volume.restrict T| ≤
        ∫ x, |entropyIntegrand (f i) x| ∂volume.restrict T :=
      abs_integral_le_integral_abs
    have hbound : (∫ x in T, |entropyIntegrand (f i) x|) < ε/8 := by
      calc
        (∫ x in T, |entropyIntegrand (f i) x|) ≤
            (Real.log K/K^(p-1))*C + Real.log K*((N:ℝ)^2)⁻¹*M +
              c⁻¹*M + (∫ x in T, entropyGaussian c x) := by
                simpa [T, mul_assoc] using htail
        _ < ε/8 := by nlinarith [hKsmall,hNsmall,hcsmall,hGsmall]
    simpa [T] using lt_of_le_of_lt hnorm hbound
  have htail₀ : |∫ x in T, entropyIntegrand f₀ x| < ε/8 := by
    have htail := h₀.tail_entropy_le hp hcpos hKlarge hNpos
    have hnorm : |∫ x, entropyIntegrand f₀ x ∂volume.restrict T| ≤
        ∫ x, |entropyIntegrand f₀ x| ∂volume.restrict T :=
      abs_integral_le_integral_abs
    have hbound : (∫ x in T, |entropyIntegrand f₀ x|) < ε/8 := by
      calc
        (∫ x in T, |entropyIntegrand f₀ x|) ≤
            (Real.log K/K^(p-1))*C + Real.log K*((N:ℝ)^2)⁻¹*M +
              c⁻¹*M + (∫ x in T, entropyGaussian c x) := by
                simpa [T, mul_assoc] using htail
        _ < ε/8 := by nlinarith [hKsmall,hNsmall,hcsmall,hGsmall]
    simpa [T] using lt_of_le_of_lt hnorm hbound
  have hballDiff : |(∫ x in S, entropyIntegrand (f i) x) -
      (∫ x in S, entropyIntegrand f₀ x)| < 3*ε/4 := by
    have hdecomp : (∫ x in S, entropyIntegrand (f i) x) -
        (∫ x in S, entropyIntegrand f₀ x) =
        ((∫ x in S, entropyIntegrand (f i) x) -
          (∫ x in S, clippedEntropy K (f i x))) +
        ((∫ x in S, clippedEntropy K (f i x)) -
          (∫ x in S, clippedEntropy K (f₀ x))) +
        ((∫ x in S, clippedEntropy K (f₀ x)) -
          (∫ x in S, entropyIntegrand f₀ x)) := by ring
    rw [hdecomp]
    have hclip₀' : |(∫ x in S, clippedEntropy K (f₀ x)) -
        (∫ x in S, entropyIntegrand f₀ x)| ≤ 2*(Real.log K/K^(p-1))*C := by
      simpa only [abs_sub_comm] using hball₀
    calc
      |((∫ x in S, entropyIntegrand (f i) x) -
          (∫ x in S, clippedEntropy K (f i x))) +
        ((∫ x in S, clippedEntropy K (f i x)) -
          (∫ x in S, clippedEntropy K (f₀ x))) +
        ((∫ x in S, clippedEntropy K (f₀ x)) -
          (∫ x in S, entropyIntegrand f₀ x))| ≤
          |(∫ x in S, entropyIntegrand (f i) x) -
          (∫ x in S, clippedEntropy K (f i x))| +
          |(∫ x in S, clippedEntropy K (f i x)) -
          (∫ x in S, clippedEntropy K (f₀ x))| +
          |(∫ x in S, clippedEntropy K (f₀ x)) -
          (∫ x in S, entropyIntegrand f₀ x)| := by
            calc
              _ ≤ |((∫ x in S, entropyIntegrand (f i) x) -
                  (∫ x in S, clippedEntropy K (f i x))) +
                  ((∫ x in S, clippedEntropy K (f i x)) -
                    (∫ x in S, clippedEntropy K (f₀ x)))| +
                  |(∫ x in S, clippedEntropy K (f₀ x)) -
                    (∫ x in S, entropyIntegrand f₀ x)| := abs_add_le _ _
              _ ≤ _ := by gcongr; exact abs_add_le _ _
      _ < 3*ε/4 := by nlinarith [hballI,hclipi,hclip₀',hKsmall]
  have htailDiff : |(∫ x in T, entropyIntegrand (f i) x) -
      (∫ x in T, entropyIntegrand f₀ x)| < ε/4 := by
    calc
      |(∫ x in T, entropyIntegrand (f i) x) -
          (∫ x in T, entropyIntegrand f₀ x)| ≤
          |∫ x in T, entropyIntegrand (f i) x| +
            |∫ x in T, entropyIntegrand f₀ x| := abs_sub _ _
      _ < ε/4 := by linarith [htailI,htail₀]
  have hdecomp : (∫ x, entropyIntegrand (f i) x) -
      (∫ x, entropyIntegrand f₀ x) =
      ((∫ x in S, entropyIntegrand (f i) x) -
        (∫ x in S, entropyIntegrand f₀ x)) +
      ((∫ x in T, entropyIntegrand (f i) x) -
        (∫ x in T, entropyIntegrand f₀ x)) := by rw [hsplitI,hsplit₀]; ring
  rw [Real.dist_eq]
  calc
    |(∫ x, entropyIntegrand (f i) x) - (∫ x, entropyIntegrand f₀ x)| ≤
        |(∫ x in S, entropyIntegrand (f i) x) -
          (∫ x in S, entropyIntegrand f₀ x)| +
        |(∫ x in T, entropyIntegrand (f i) x) -
          (∫ x in T, entropyIntegrand f₀ x)| := by rw [hdecomp]; exact abs_add_le _ _
    _ < ε := by linarith [hballDiff,htailDiff]

private theorem density_second_moment_integral {ρ : Space d → ℝ}
    (hρ : Density ρ) (hs : Standard (densityMeasure ρ)) :
    Integrable (fun x => r2 x * ρ x) ∧
      (∫ x, r2 x * ρ x) = (d:ℝ) := by
  have hμ : Integrable r2 (densityMeasure ρ) := hs.toSecondMoments.total.integrable
  have hvol : Integrable (fun x => r2 x * ρ x) := by
    unfold densityMeasure at hμ
    rw [integrable_withDensity_iff_integrable_smul₀'
      hρ.integrable.aemeasurable.ennreal_ofReal
      (ae_of_all _ fun x => ENNReal.ofReal_lt_top)] at hμ
    simpa only [ENNReal.toReal_ofReal (hρ.nonneg _), smul_eq_mul, mul_comm] using hμ
  have hformula : (∫ x, r2 x ∂densityMeasure ρ) = ∫ x, ρ x*r2 x := by
    unfold densityMeasure
    rw [integral_withDensity_eq_integral_toReal_smul₀
      hρ.integrable.aemeasurable.ennreal_ofReal
      (ae_of_all _ fun x => ENNReal.ofReal_lt_top) (fun x => r2 x)]
    apply integral_congr_ae
    filter_upwards with x
    simp only [ENNReal.toReal_ofReal (hρ.nonneg x), smul_eq_mul]
  refine ⟨hvol,?_⟩
  calc
    (∫ x, r2 x*ρ x) = ∫ x, r2 x ∂densityMeasure ρ := by
      rw [hformula]
      congr 1
      funext x
      ring
    _ = (d:ℝ) := hs.total.value

theorem Density.entropyControl_of_power {ρ : Space d → ℝ} (hρ : Density ρ)
    (hs : Standard (densityMeasure ρ)) {p C : ℝ}
    (hpow : PowerControl ρ p C) : EntropyControl ρ p C (d:ℝ) := by
  obtain ⟨hm,hmval⟩ := density_second_moment_integral hρ hs
  exact ⟨hρ.integrable,hρ.nonneg,hpow,hm,by rw [hmval]⟩

/-- Entropy of the actual Gaussian regularizations converges to the endpoint
entropy whenever the endpoint has a uniform `Lᵖ` bound for `p>1`. -/
theorem Density.entropy_reg_tendsto {ρ : Space d → ℝ} (hρ : Density ρ)
    (hs : Standard (densityMeasure ρ)) {p C : ℝ} (hp : 1 < p)
    (hpow₀ : PowerControl ρ p C) (hpow : ∀ n, PowerControl (regDensity ρ n) p C) :
    Tendsto (fun n => ∫ x, entropyIntegrand (regDensity ρ n) x) atTop
      (𝓝 (∫ x, entropyIntegrand ρ x)) := by
  have hlocal (R : ℝ) (hR : 0 ≤ R) :
      Tendsto (fun n => ∫ x in Metric.closedBall (0 : Space d) R,
        |regDensity ρ n x - ρ x|) atTop (𝓝 0) := by
    have hglob := hρ.gaussian_L1 (fun n => (rescaling_reg n).1)
      (fun n => (rescaling_reg n).2.1) tendsto_regR tendsto_regS
    have hlocle (n : ℕ) :
        (∫ x in Metric.closedBall (0 : Space d) R, |regDensity ρ n x - ρ x|) ≤
          ∫ x, |regDensity ρ n x - ρ x| := by
      let S : Set (Space d) := Metric.closedBall (0 : Space d) R
      have hdiff : Integrable (fun x => |regDensity ρ n x - ρ x|) :=
        ((hs.reg_density n).integrable.sub hρ.integrable).abs
      have hInd : Integrable (S.indicator
          (fun x => |regDensity ρ n x - ρ x|)) :=
        hdiff.indicator Metric.isClosed_closedBall.measurableSet
      have hle := integral_mono_ae hInd hdiff (ae_of_all _ fun x => by
        by_cases hx : x ∈ S
        · simp [Set.indicator_of_mem hx]
        · simp [Set.indicator, hx])
      rw [integral_indicator Metric.isClosed_closedBall.measurableSet] at hle
      simpa [S] using hle
    have hlocnonneg (n : ℕ) : 0 ≤
        ∫ x in Metric.closedBall (0 : Space d) R, |regDensity ρ n x - ρ x| :=
      integral_nonneg fun _ => abs_nonneg _
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hglob
      (Eventually.of_forall hlocnonneg) (Eventually.of_forall hlocle)
  have hctrl₀ := hρ.entropyControl_of_power hs hpow₀
  have hctrl : ∀ n, EntropyControl (regDensity ρ n) p C (d:ℝ) := fun n =>
    (hs.reg_density n).entropyControl_of_power (hs.reg_standard n) (hpow n)
  exact entropy_integral_tendsto_of_localL1 hp hctrl₀
    (Filter.Eventually.of_forall hctrl) hlocal

theorem MomentFlow.entropy_regularization_endpoint {ν : Curve d} {t : ℝ}
    (h : MomentFlow ν) (hS : StaticEstimate d) (ht : 0 < t)
    {ρ : Space d → ℝ} (hρ : Density ρ) (he : ν t = densityMeasure ρ) :
    Tendsto (fun n => entropyValue ν (regR n) (regS n) t) atTop
      (𝓝 (∫ x, entropyIntegrand ρ x)) := by
  have hs : Standard (densityMeasure ρ) := he ▸ h.normal t ht.le
  obtain ⟨p,C,hp,hC,hpow₀,hpow⟩ := h.endpoint_power hS ht hρ he
  have hlim := hρ.entropy_reg_tendsto hs hp hpow₀ hpow
  have heq : (fun n => entropyValue ν (regR n) (regS n) t) =ᶠ[atTop]
      (fun n => ∫ x, entropyIntegrand (regDensity ρ n) x) := by
    filter_upwards with n
    simp [entropyValue, entropyDensity, flowDensity, flowLog, entropyIntegrand,
      regDensity, logMix, he]
  exact hlim.congr' heq.symm

end
end Landau.Velocity
