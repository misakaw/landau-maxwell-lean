module

public import Landau.FlowDecay
public import Landau.EnvelopeIntegral
public import Landau.Adjoint

@[expose] public section

/-!
# Entropy balance for the actual Gaussian regularization

The proof first keeps the spatial cutoff.  The entropy chain rule turns the
time derivative into the forward generator applied to `f log f`, minus the
Fisher density, plus the unit-mass drift term.  The existing generator cutoff
identity and the Gaussian envelopes then remove the cutoff.
-/

namespace Landau.Velocity

open MeasureTheory Set Filter Topology
open scoped ContDiff Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000

variable {d : ℕ} {ν : Curve d} {r s a b : ℝ}

def entropyDensity (ν : Curve d) (r s t : ℝ) (x : Space d) :=
  flowDensity ν r s t x * flowLog ν r s t x

def entropyValue (ν : Curve d) (r s t : ℝ) :=
  ∫ x, entropyDensity ν r s t x

theorem generator_entropy_chain (w : Channel d → ℝ) (u : Space d → ℝ)
    (x : Space d) (hu : ContDiff ℝ ∞ u) :
    generator w (fun y => Real.exp (u y) * u y) x =
      Real.exp (u x) * ((1 + u x) * logRate w u x + gamma w u x - (d:ℝ)) := by
  unfold generator logRate
  rw [laplace_exp_mul w x hu hu, euler_mul hu.exp hu x, euler_exp hu]
  simp only [gamma]
  ring

theorem mix_bound (μ : Measure (Space d)) [IsProbabilityMeasure μ]
    (r : ℝ) {s : ℝ} (hs : 0 < s) (x : Space d) :
    mix μ r s x ≤ (Real.sqrt (Real.pi * (2*s)))⁻¹ ^ d := by
  unfold mix
  calc
    (∫ y, kernel r s x y ∂μ) ≤ ∫ _y, (Real.sqrt (Real.pi * (2*s)))⁻¹ ^ d ∂μ :=
      integral_mono (integrable_kernel_right x r μ hs)
        (integrable_const ((Real.sqrt (Real.pi * (2*s)))⁻¹ ^ d))
        (fun y => by simpa [kernel] using gauss_bound (x-r • y) hs)
    _ = (Real.sqrt (Real.pi * (2*s)))⁻¹ ^ d := by simp

private theorem neg_mul_log_bound (z A : ℝ) (hz : 0 < z) (_A_nonneg : 0 ≤ A) :
    -(z * Real.log z) ≤ A*z + Real.exp (-A-1) := by
  have he := Real.add_one_le_exp (-Real.log z - A - 1)
  have hm := mul_le_mul_of_nonneg_left he hz.le
  have hexp : z * Real.exp (-Real.log z - A - 1) = Real.exp (-A-1) := by
    rw [show -Real.log z - A - 1 = -Real.log z + (-A-1) by ring,
      Real.exp_add, Real.exp_neg, Real.exp_log hz]
    field_simp
  calc
    -(z * Real.log z) = z * (-Real.log z - A - 1 + 1) + A*z := by ring
    _ ≤ z * Real.exp (-Real.log z - A - 1) + A*z := by
      nlinarith [hm]
    _ = A*z + Real.exp (-A-1) := by rw [hexp]; ring

private theorem entropy_abs_bound (z A C : ℝ) (hz : 0 < z) (hA : 0 ≤ A)
    (hC : 0 ≤ C) (hlog : Real.log z ≤ C) :
    |z * Real.log z| ≤ (C + A)*z + Real.exp (-A-1) := by
  have hu : z * Real.log z ≤ C*z := by
    calc z * Real.log z ≤ z*C := mul_le_mul_of_nonneg_left hlog hz.le
      _ = C*z := by ring
  have hl : -(z * Real.log z) ≤ A*z + Real.exp (-A-1) := neg_mul_log_bound z A hz hA
  have hAz : 0 ≤ A*z := mul_nonneg hA hz.le
  have hright : 0 ≤ (C+A)*z + Real.exp (-A-1) := by positivity
  have hupper : z * Real.log z ≤ (C+A)*z + Real.exp (-A-1) := by
    calc z * Real.log z ≤ C*z := hu
      _ ≤ (C+A)*z + Real.exp (-A-1) := by
        have hCz : 0 ≤ C*z := mul_nonneg hC hz.le
        have hex : 0 ≤ Real.exp (-A-1) := (Real.exp_pos _).le
        nlinarith
  have hlower : -((C+A)*z + Real.exp (-A-1)) ≤ z * Real.log z := by
    nlinarith
  rw [abs_le]
  exact ⟨hlower,hupper⟩

theorem entropy_weighted_density_integrable (h : MomentFlow ν) (hrs : Rescaling r s)
    (ha : 0 ≤ a) (_hab : a ≤ b) :
    Integrable (fun z : Phase d => momentWeight z.2 * flowDensity ν r s z.1 z.2)
      (slab a b) := by
  let p : Space d → ℝ := gauss s
  have hw : NormalizedWeak ν := h.toNormalizedWeak
  have hmaj := hw.integrable_majorant (r := r) (b := b) (p := p)
    (GaussTerm.normal hrs.2.1) ha (fun t ht x => by
      let _ := (h.normal t ht).prob
      have hf : 0 < mix (ν t) r s x := mix_pos x r (ν t) hrs.2.1
      have hmix : average (ν t) r p x = mix (ν t) r s x := rfl
      rw [hmix]
      exact mul_nonneg (by unfold momentWeight; nlinarith [r2_nonneg x]) hf.le)
  have hmix_eq (t : ℝ) (ht : 0 ≤ t) (x : Space d) :
      mix (ν t) r s x = average (ν t) r p x := by
    let _ := (h.normal t ht).prob
    rfl
  refine hmaj.congr ?_
  filter_upwards [ae_window] with z hz
  rw [flowDensity, hmix_eq z.1 (ha.trans hz.1.1) z.2]

theorem entropy_tail_gauss_term :
    GaussTerm (fun x : Space d => Real.exp (-r2 x - 1)) := by
  let K : ℝ := (Real.sqrt (Real.pi * (2*(1/2:ℝ))))⁻¹ ^ d
  have hK : 0 < K := by dsimp [K]; positivity
  have heq : (fun x : Space d => Real.exp (-r2 x - 1)) =
      fun x => (Real.exp (-1) / K) * gauss (1/2:ℝ) x := by
    funext x
    have hg : gauss (1/2:ℝ) x = K * Real.exp (-r2 x) := by
      simp [gauss, K]
    rw [hg, show -r2 x - 1 = -r2 x + (-1) by ring, Real.exp_add]
    field_simp [ne_of_gt hK]
  rw [heq]
  exact (GaussTerm.normal (show 0 < (1/2:ℝ) by norm_num)).scale _

theorem entropy_gaussian_integrable :
    Integrable (fun z : Phase d => Real.exp (-r2 z.2 - 1)) (slab a b) := by
  have hsp : Integrable (fun x : Space d => Real.exp (-r2 x - 1)) :=
    entropy_tail_gauss_term.integrable
  have hc : ContinuousOn (fun z : Phase d => Real.exp (-r2 z.2 - 1)) (window a b) := by
    have hh : Continuous (fun z : Phase d => -r2 z.2 - 1) := by fun_prop
    exact hh.rexp.continuousOn
  have hm := window_measurable hc
  apply (integrable_prod_iff (f := fun z : Phase d => Real.exp (-r2 z.2 - 1)) hm).mpr
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact hsp
  · have ht : Integrable (fun _ : ℝ => ∫ x : Space d, Real.exp (-r2 x - 1))
        (volume.restrict (Icc a b)) := integrable_const _
    refine ht.congr (ae_of_all _ fun t => ?_)
    simp only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

theorem entropy_slice_integrable (μ : Measure (Space d)) (hn : Standard μ)
    (r : ℝ) {s : ℝ} (hs : 0 < s) :
    Integrable (fun x => mix μ r s x * logMix μ r s x) volume := by
  let _ := hn.prob
  let C : ℝ := (Real.sqrt (Real.pi * (2*s)))⁻¹ ^ d
  let L : ℝ := max (Real.log C) 0
  have hL : 0 ≤ L := le_max_right _ _
  have hweighted : Integrable (fun x : Space d => momentWeight x * mix μ r s x) := by
    have hm := hn.mean_average_weighted r (GaussTerm.normal hs)
    have heq : (fun x : Space d => momentWeight x * average μ r (gauss s) x) =
        fun x => momentWeight x * mix μ r s x := by funext x; rfl
    exact hm.integrable.congr (ae_of_all _ fun x => congrFun heq x)
  have htail : Integrable (fun x : Space d => Real.exp (-r2 x - 1)) :=
    entropy_tail_gauss_term.integrable
  have hdom : Integrable (fun x : Space d =>
      (L+1) * (momentWeight x * mix μ r s x) + Real.exp (-r2 x - 1)) :=
    (hweighted.const_mul (L+1)).add htail
  have hle : ∀ᵐ x ∂volume, |mix μ r s x * logMix μ r s x| ≤
      (L+1) * (momentWeight x * mix μ r s x) + Real.exp (-r2 x - 1) := by
    filter_upwards [ae_of_all _ fun x => True.intro] with x hx
    have hf := mix_pos x r μ hs
    have hfc := mix_bound μ r hs x
    have hcpos : 0 < C := by
      have hspos : 0 < Real.pi * (2*s) := mul_pos Real.pi_pos (by linarith [hs])
      have hrpos : 0 < Real.sqrt (Real.pi * (2*s)) := Real.sqrt_pos.2 hspos
      dsimp [C]
      exact pow_pos (inv_pos.mpr hrpos) _
    have hlog : Real.log (mix μ r s x) ≤ Real.log C := Real.log_le_log hf hfc
    have hscalar := entropy_abs_bound (mix μ r s x) (r2 x) L hf (r2_nonneg x) hL
      (hlog.trans (le_max_left _ _))
    have hcoeff : L + r2 x ≤ (L+1)*(1+r2 x) := by
      nlinarith [mul_nonneg hL (r2_nonneg x)]
    have hmul := mul_le_mul_of_nonneg_right hcoeff hf.le
    have hweight : (L+1)*(1+r2 x)*mix μ r s x =
        (L+1)*(momentWeight x*mix μ r s x) := by simp [momentWeight]; ring
    rw [hweight] at hmul
    have hsimp : |mix μ r s x * logMix μ r s x| =
        |mix μ r s x * Real.log (mix μ r s x)| := by rfl
    rw [hsimp]
    linarith [hscalar, hmul]
  have hc : Continuous (fun x : Space d => mix μ r s x * logMix μ r s x) :=
    (smooth_mix r μ hs).continuous.mul (smooth_logMix μ r hs).continuous
  exact hdom.mono' hc.aestronglyMeasurable hle

theorem entropy_integrable (h : MomentFlow ν) (hrs : Rescaling r s)
    (ha : 0 ≤ a) (hab : a ≤ b) :
    Integrable (fun z : Phase d => entropyDensity ν r s z.1 z.2) (slab a b) := by
  let C : ℝ := (Real.sqrt (Real.pi * (2*s)))⁻¹ ^ d
  let L : ℝ := max (Real.log C) 0
  let E : Phase d → ℝ := fun z => entropyDensity ν r s z.1 z.2
  have hL : 0 ≤ L := le_max_right _ _
  have hweighted := entropy_weighted_density_integrable (h := h) hrs ha hab
  have hgauss := entropy_gaussian_integrable (d := d) (a := a) (b := b)
  have hbound : ∀ᵐ z ∂slab a b,
      ‖E z‖ ≤ (L + r2 z.2) * flowDensity ν r s z.1 z.2 +
        Real.exp (-r2 z.2 - 1) := by
    filter_upwards [ae_window] with z hz
    let _ := (h.normal z.1 (ha.trans hz.1.1)).prob
    have hf := mix_pos z.2 r (ν z.1) hrs.2.1
    have hfc := mix_bound (ν z.1) r hrs.2.1 z.2
    have hcpos : 0 < C := by
      have hspos : 0 < Real.pi * (2*s) := mul_pos Real.pi_pos (by linarith [hrs.2.1])
      have hrpos : 0 < Real.sqrt (Real.pi * (2*s)) := Real.sqrt_pos.2 hspos
      dsimp [C]
      exact pow_pos (inv_pos.mpr hrpos) _
    have hlog : Real.log (flowDensity ν r s z.1 z.2) ≤ Real.log C := by
      exact Real.log_le_log hf hfc
    have hclog : Real.log C ≤ L := le_max_left _ _
    have hL : 0 ≤ L := le_max_right _ _
    have hscalar := entropy_abs_bound (flowDensity ν r s z.1 z.2) (r2 z.2)
      L hf (r2_nonneg z.2) hL (hlog.trans hclog)
    have hscalar' : mix (ν z.1) r s z.2 *
        |Real.log (mix (ν z.1) r s z.2)| ≤
        (L + r2 z.2) * mix (ν z.1) r s z.2 + Real.exp (-r2 z.2 - 1) := by
      have hh := hscalar
      rw [flowDensity] at hh
      rw [abs_mul, abs_of_pos hf] at hh
      exact hh
    change ‖flowDensity ν r s z.1 z.2 * flowLog ν r s z.1 z.2‖ ≤ _
    rw [Real.norm_eq_abs, flowDensity, flowLog, abs_mul, abs_of_pos hf]
    simpa [logMix] using hscalar'
  have hdom : Integrable (fun z : Phase d =>
      (L+1) * (momentWeight z.2 * flowDensity ν r s z.1 z.2) +
        Real.exp (-r2 z.2 - 1)) (slab a b) := (hweighted.const_mul (L+1)).add hgauss
  have hle : ∀ᵐ z ∂slab a b,
      ‖E z‖ ≤ (L+1) * (momentWeight z.2 * flowDensity ν r s z.1 z.2) +
        Real.exp (-r2 z.2 - 1) := by
    filter_upwards [hbound, ae_window] with z hb hz
    have hf : 0 < flowDensity ν r s z.1 z.2 := by
      let _ := (h.normal z.1 (ha.trans hz.1.1)).prob
      exact mix_pos z.2 r (ν z.1) hrs.2.1
    have hcoeff : L + r2 z.2 ≤ (L+1)*(1+r2 z.2) := by
      have hr2 := r2_nonneg z.2
      nlinarith [mul_nonneg hL (r2_nonneg z.2)]
    have hmul := mul_le_mul_of_nonneg_right hcoeff hf.le
    have hweight : (L+1)*(1+r2 z.2)*flowDensity ν r s z.1 z.2 =
        (L+1)*(momentWeight z.2*flowDensity ν r s z.1 z.2) := by
      simp [momentWeight]
      ring
    rw [hweight] at hmul
    linarith [hb, hmul]
  have hc : ContinuousOn E (window a b) := by
    have hj := h.joint_log r hrs.2.1
    have hsub : window a b ⊆ Ici (0:ℝ) ×ˢ (univ : Set (Space d)) := by
      intro z hz
      exact ⟨ha.trans hz.1.1, mem_univ _⟩
    refine ((hj.exp.mul hj).cont).mono hsub |>.congr ?_
    intro z hz
    let _ := (h.normal z.1 (ha.trans hz.1.1)).prob
    change mix (ν z.1) r s z.2 * logMix (ν z.1) r s z.2 =
      Real.exp (logMix (ν z.1) r s z.2) * logMix (ν z.1) r s z.2
    rw [← exp_logMix (ν z.1) r hrs.2.1 z.2]
  exact hdom.mono' (window_measurable hc) hle

def entropyTimeDensity (ν : Curve d) (r s t : ℝ) (x : Space d) :=
  (1 + flowLog ν r s t x) * flowRhs ν r s t x

theorem entropy_local_identity (h : MomentFlow ν) (hrs : Rescaling r s)
    {t : ℝ} (ht : 0 ≤ t) (x : Space d) :
    entropyTimeDensity ν r s t x =
      generator (fieldWeights (flowCoeff ν r s) t)
        (fun y => entropyDensity ν r s t y) x -
      energyDensity (flowCoeff ν r s) (flowLog ν r s) (t,x) +
      (d:ℝ) * flowDensity ν r s t x := by
  let _ := (h.normal t ht).prob
  let u := flowLog ν r s t
  let w := fieldWeights (flowCoeff ν r s) t
  have hu : ContDiff ℝ ∞ u := smooth_logMix (ν t) r hrs.2.1
  have hefun : flowDensity ν r s t = fun y => Real.exp (u y) := by
    funext y
    exact (exp_logMix (ν t) r hrs.2.1 y).symm
  have he : flowDensity ν r s t x = Real.exp (u x) := congrFun hefun x
  have hrate : flowRhs ν r s t x = flowDensity ν r s t x * logRate w u x := by
    unfold flowRhs
    rw [hefun]
    exact logRate_equation w x hu
  have hEfun : (fun y => entropyDensity ν r s t y) =
      fun y => Real.exp (u y) * u y := by
    funext y
    change flowDensity ν r s t y * flowLog ν r s t y = _
    rw [congrFun hefun y]
  have henergy : energyDensity (flowCoeff ν r s) (flowLog ν r s) (t,x) =
      Real.exp (u x) * gamma w u x := by rfl
  have hchain := generator_entropy_chain w u x hu
  rw [entropyTimeDensity, hrate, hEfun, hchain, henergy, he]
  change (1 + u x) * (Real.exp (u x) * logRate w u x) =
      Real.exp (u x) * ((1+u x)*logRate w u x + gamma w u x - (d:ℝ)) -
        Real.exp (u x) * gamma w u x + (d:ℝ) * Real.exp (u x)
  ring

theorem entropy_time_deriv (h : MomentFlow ν) (hrs : Rescaling r s)
    {t : ℝ} (ht : 0 < t) (x : Space d) :
    HasDerivAt (fun z => entropyDensity ν r s z x)
      (entropyTimeDensity ν r s t x) t := by
  have hp := (h.log_pair hrs).evolution x t ht
  have hf := h.density_deriv x hrs ht
  have hrate : flowRhs ν r s t x =
      flowDensity ν r s t x * logSpeed (flowCoeff ν r s) (flowLog ν r s) t x := by
    let _ := (h.normal t ht.le).prob
    let u := flowLog ν r s t
    have hefun : flowDensity ν r s t = fun y => Real.exp (u y) := by
      funext y
      exact (exp_logMix (ν t) r hrs.2.1 y).symm
    unfold flowRhs
    rw [hefun, logSpeed]
    exact logRate_equation (fieldWeights (flowCoeff ν r s) t) x
      (smooth_logMix (ν t) r hrs.2.1)
  convert hf.mul hp using 1
  · rfl
  · unfold entropyTimeDensity
    rw [hrate]
    ring

namespace MomentFlow

theorem entropy_balance (h : MomentFlow ν) (hrs : Rescaling r s)
    (ha : 0 ≤ a) (hab : a ≤ b) :
    entropyValue ν r s a - entropyValue ν r s b =
      ∫ t in Icc a b, production (flowLog ν r s t) (flowCoeff ν r s t) (order d) := by
  let H : Phase d → ℝ := fun z => entropyDensity ν r s z.1 z.2
  let S : Phase d → ℝ := fun z => entropyTimeDensity ν r s z.1 z.2
  let E : Phase d → ℝ := fun z => energyDensity (flowCoeff ν r s) (flowLog ν r s) z
  let P : Phase d → ℝ := fun z => flowDensity ν r s z.1 z.2
  let G : Phase d → ℝ := fun z =>
    generator (fieldWeights (flowCoeff ν r s) z.1) (fun x => entropyDensity ν r s z.1 x) z.2
  have hwin : window a b ⊆ Ici (0:ℝ) ×ˢ (univ : Set (Space d)) := by
    intro z hz
    exact ⟨ha.trans hz.1.1, mem_univ _⟩
  have hlogJoint := h.joint_log r hrs.2.1
  have hdensityJoint := h.joint_density r hrs.2.1
  have hEntropyJoint : Joint (Ici 0) (fun t => entropyDensity ν r s t) := by
    refine (hlogJoint.exp.mul hlogJoint).congr ?_
    intro t ht x
    let _ := (h.normal t ht).prob
    change Real.exp (logMix (ν t) r s x) * logMix (ν t) r s x =
      mix (ν t) r s x * logMix (ν t) r s x
    rw [exp_logMix (ν t) r hrs.2.1 x]
  have hW : ∀ c, ContinuousOn
      (fun t => fieldWeights (flowCoeff ν r s) t c) (Ici 0) :=
    fieldWeights_cont h.coeff_continuous
  have hRhsJoint : Joint (Ici 0) (flowRhs ν r s) := by
    exact (hdensityJoint.generator_cont hW).congr (fun _ _ _ => rfl)
  have hTimeJoint : Joint (Ici 0) (entropyTimeDensity ν r s) := by
    have htemp := ((Joint.const 1).add hlogJoint).mul hRhsJoint
    exact htemp.congr (fun _ _ _ => rfl)
  have hEcont : ContinuousOn H (window a b) := (hEntropyJoint.cont).mono hwin
  have hScont : ContinuousOn S (window a b) := (hTimeJoint.cont).mono hwin
  have hGcont : ContinuousOn G (window a b) :=
    (hEntropyJoint.generator_cont hW).cont.mono hwin
  have hDcont : ContinuousOn P (window a b) := (hdensityJoint.cont).mono hwin
  have hflow := h.smoothed (b := b) hrs ha
  have hHint : Integrable H (slab a b) := by
    simpa [H] using entropy_integrable (h := h) hrs ha hab
  have hEint : Integrable E (slab a b) := hflow.e_int
  have hPweighted : Integrable (fun z : Phase d => momentWeight z.2 * P z) (slab a b) :=
    entropy_weighted_density_integrable (h := h) hrs ha hab
  have hPint : Integrable P (slab a b) := by
    refine hPweighted.mono' (window_measurable hDcont) ?_
    filter_upwards [ae_window] with z hz
    let _ := (h.normal z.1 (ha.trans hz.1.1)).prob
    have hpos : 0 < P z := mix_pos z.2 r (ν z.1) hrs.2.1
    have hweight : 1 ≤ momentWeight z.2 := by
      unfold momentWeight
      linarith [r2_nonneg z.2]
    calc
      ‖P z‖ = 1 * P z := by rw [Real.norm_eq_abs, abs_of_pos hpos]; ring
      _ ≤ momentWeight z.2 * P z := mul_le_mul_of_nonneg_right hweight hpos.le
  have hgenI (n : ℕ) : Integrable (localize n G) (slab a b) :=
    localized_integrable n hGcont
  have henergyI (n : ℕ) : Integrable (localize n E) (slab a b) :=
    localized_integrable n hflow.e_cont
  have hdensityI (n : ℕ) : Integrable (localize n P) (slab a b) :=
    localized_integrable n hDcont
  have htimeI (n : ℕ) :
      (∫ z, localize n S z ∂slab a b) =
        truncated (fun x => entropyDensity ν r s b x) n -
          truncated (fun x => entropyDensity ν r s a x) n := by
    have hderiv : ∀ x t, t ∈ Ioo a b →
        HasDerivAt (fun z => H (z,x)) (S (t,x)) t := by
      intro x t ht
      simpa [H, S] using entropy_time_deriv h hrs (ha.trans_lt ht.1) x
    have htime := local_time_integral (d := d) (a := a) (b := b)
      (F := H) (G := S) n hab hEcont hScont hderiv
    exact htime
  have hgenSlice (n : ℕ) :
      (∫ z, localize n G z ∂slab a b) =
        (∫ z, boundary (flowCoeff ν r s) H n z ∂slab a b) := by
    exact slice_mean_gen (q := order d) n hflow.coefficients hHint
      (fun t ht => hEntropyJoint.smooth t (ha.trans ht.1)) hGcont
      (fun _ _ _ => rfl)
  have hcutDecomp (n : ℕ) :
      (truncated (fun x => entropyDensity ν r s b x) n -
        truncated (fun x => entropyDensity ν r s a x) n) =
      (∫ z, boundary (flowCoeff ν r s) H n z ∂slab a b) -
        (∫ z, localize n E z ∂slab a b) +
        (d:ℝ) * (∫ z, localize n P z ∂slab a b) := by
    have hdecomp : localize n S =ᵐ[slab a b]
        fun z => (localize n G z - localize n E z) + (d:ℝ) * localize n P z := by
      filter_upwards [ae_window] with z hz
      simp only [localize]
      change cut n z.2 * entropyTimeDensity ν r s z.1 z.2 =
        cut n z.2 * generator (fieldWeights (flowCoeff ν r s) z.1)
          (fun x => entropyDensity ν r s z.1 x) z.2 -
        cut n z.2 * energyDensity (flowCoeff ν r s) (flowLog ν r s) z +
        (d:ℝ) * (cut n z.2 * flowDensity ν r s z.1 z.2)
      rw [entropy_local_identity h hrs (ha.trans hz.1.1) z.2]
      ring
    have hsplit : (∫ z, localize n S z ∂slab a b) =
        (∫ z, localize n G z ∂slab a b) -
          (∫ z, localize n E z ∂slab a b) +
          (d:ℝ) * (∫ z, localize n P z ∂slab a b) := by
      calc
        _ = ∫ z, (localize n G z - localize n E z) + (d:ℝ)*localize n P z ∂slab a b :=
          integral_congr_ae hdecomp
        _ = _ := by
          calc
            (∫ z, (localize n G z - localize n E z) +
                (d:ℝ) * localize n P z ∂slab a b) =
              (∫ z, localize n G z - localize n E z ∂slab a b) +
                ∫ z, (d:ℝ) * localize n P z ∂slab a b :=
                  integral_add (hgenI n |>.sub (henergyI n)) (hdensityI n |>.const_mul _)
            _ = _ := by rw [integral_sub (hgenI n) (henergyI n), integral_const_mul]
    rw [htimeI n, hgenSlice n] at hsplit
    exact hsplit
  have haStandard : Standard (ν a) := h.normal a ha
  have hbStandard : Standard (ν b) := h.normal b (ha.trans hab)
  have hEntropyA : Integrable (fun x => mix (ν a) r s x * logMix (ν a) r s x) volume :=
    entropy_slice_integrable (ν a) haStandard r hrs.2.1
  have hEntropyB : Integrable (fun x => mix (ν b) r s x * logMix (ν b) r s x) volume :=
    entropy_slice_integrable (ν b) hbStandard r hrs.2.1
  have htrA := truncated_tendsto hEntropyA
  have htrB := truncated_tendsto hEntropyB
  have hbnd := hflow.coefficients.boundary_limit hHint
  have henergy := localized_converges hflow.e_int
  have hdensity := localized_converges hPint
  have hmass : (∫ z, P z ∂slab a b) = b-a := by
    rw [integral_prod _ hPint]
    have hslice : (fun t => ∫ x, P (t,x)) =ᵐ[volume.restrict (Icc a b)] (fun _ => (1:ℝ)) := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      let _ := (h.normal t (ha.trans ht.1)).prob
      exact (mean_mix (ν t) r hrs.2.1).value
    rw [integral_congr_ae hslice]
    simp [hab]
  have hprod :
      (∫ z, E z ∂slab a b) - (d:ℝ)*(b-a) =
        ∫ t in Icc a b, production (flowLog ν r s t) (flowCoeff ν r s t) (order d) := by
    have hEintegrable : Integrable (fun t : ℝ => ∫ x, E (t,x))
        (volume.restrict (Icc a b)) := hflow.e_int.integral_prod_left
    have hinner : (fun t => ∫ x, E (t,x)) =ᵐ[volume.restrict (Icc a b)]
        (fun t => fisher (flowLog ν r s t) (flowCoeff ν r s t) (order d)) := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      exact (hflow.mean_energy_at ht).value
    have hprod' :
        (∫ t in Icc a b, (∫ x, E (t,x)) - (d:ℝ)) =
          ∫ t in Icc a b, production (flowLog ν r s t) (flowCoeff ν r s t) (order d) := by
      apply integral_congr_ae
      filter_upwards [hinner] with t ht
      simp only [production]
      rw [ht]
    have hconst : (∫ t in Icc a b, (d:ℝ)) = (d:ℝ)*(b-a) := by
      simp [hab]
      ring
    calc
      (∫ z, E z ∂slab a b) - (d:ℝ)*(b-a) =
          (∫ t in Icc a b, (∫ x, E (t,x))) - ∫ t in Icc a b, (d:ℝ) := by
            rw [integral_prod _ hflow.e_int, hconst]
      _ = ∫ t in Icc a b, (∫ x, E (t,x)) - (d:ℝ) :=
        (integral_sub hEintegrable (integrable_const (d:ℝ))).symm
      _ = ∫ t in Icc a b, production (flowLog ν r s t) (flowCoeff ν r s t) (order d) := hprod'
  let Aseq : ℕ → ℝ := fun n => truncated (fun x => entropyDensity ν r s a x) n
  let Bseq : ℕ → ℝ := fun n => truncated (fun x => entropyDensity ν r s b x) n
  let Cseq : ℕ → ℝ := fun n => ∫ z, boundary (flowCoeff ν r s) H n z ∂slab a b
  let Ese : ℕ → ℝ := fun n => ∫ z, localize n E z ∂slab a b
  let Dseq : ℕ → ℝ := fun n => ∫ z, localize n P z ∂slab a b
  have hfinite : ∀ n, Bseq n - Aseq n = Cseq n - Ese n + (d:ℝ)*Dseq n :=
    hcutDecomp
  have hleft : Tendsto (fun n => Bseq n-Aseq n) atTop
      (𝓝 (entropyValue ν r s b - entropyValue ν r s a)) := by
    exact htrB.sub htrA
  have hright0 : Tendsto (fun n => Cseq n-Ese n+(d:ℝ)*Dseq n) atTop
      (𝓝 ((0:ℝ) - ∫ z, E z ∂slab a b + (d:ℝ)*(∫ z, P z ∂slab a b))) := by
    simpa [Cseq, Ese, Dseq, E] using (hbnd.sub henergy).add (hdensity.const_mul (d:ℝ))
  have hright : Tendsto (fun n => Cseq n-Ese n+(d:ℝ)*Dseq n) atTop
      (𝓝 (-(∫ z, E z ∂slab a b) + (d:ℝ)*(b-a))) := by
    simpa [hmass] using hright0
  have hleft' : Tendsto (fun n => Cseq n-Ese n+(d:ℝ)*Dseq n) atTop
      (𝓝 (entropyValue ν r s b - entropyValue ν r s a)) :=
    hleft.congr' (Eventually.of_forall fun n => hfinite n)
  have hlimits := tendsto_nhds_unique hleft' hright
  have hfinal : entropyValue ν r s a - entropyValue ν r s b =
      (∫ z, E z ∂slab a b) - (d:ℝ)*(b-a) := by
    dsimp [entropyValue]
    dsimp [entropyValue] at hlimits
    linear_combination -hlimits
  exact hfinal.trans hprod

end MomentFlow

end
end Landau.Velocity
