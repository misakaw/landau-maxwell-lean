module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Topology.Order.LiminfLimsup
public import Mathlib.Topology.Instances.ENNReal.Lemmas

@[expose] public section

noncomputable section

/-!
# Scalar dynamics behind the Landau--Maxwell decay estimate

This file isolates the real-analysis part of Section 9 of the manuscript.  The
integrated balance is represented by an interval-integrable rate `g`; the
almost-everywhere static estimate is imposed on that rate.  Thus the proof
below includes the passage from the Lebesgue integral identity to absolute
continuity and the a.e. differential inequality, before applying the
nonlinear change of variables.
-/

namespace Landau.Dynamics

open MeasureTheory Set Filter
open scoped Interval Topology

/-- The rational decay profile obtained after the change of variables
`q = y / (C + y)`. -/
def decayProfile (C δ x : ℝ) : ℝ :=
  Real.exp (-2 * δ) * x / (1 + (1 - Real.exp (-2 * δ)) * x / C)

/-- The bounded Fisher-information transform. -/
def ratio (C x : ℝ) : ℝ := x / (C + x)

/-- The finite-time, initial-data-independent cap. -/
def decayCap (C δ : ℝ) : ℝ := C / (Real.exp (2 * δ) - 1)

/-- Extend the scalar profile to an infinite starting production by its sharp
limit as the initial value tends to `+∞`. -/
def extendedDecayProfile (C δ : ℝ) (x : ENNReal) : ENNReal :=
  if x = ⊤ then if 0 < δ then ENNReal.ofReal (decayCap C δ) else ⊤
  else ENNReal.ofReal (decayProfile C δ x.toReal)

theorem extendedDecayProfile_top {C δ : ℝ} (hδ : 0 < δ) :
    extendedDecayProfile C δ ⊤ = ENNReal.ofReal (decayCap C δ) := by
  simp [extendedDecayProfile, hδ]

theorem extendedDecayProfile_top_zero {C : ℝ} :
    extendedDecayProfile C 0 ⊤ = ⊤ := by
  simp [extendedDecayProfile]

private theorem decayProfile_continuousAt {C δ x : ℝ} (hC : 0 < C)
    (hδ : 0 ≤ δ) (hx : 0 ≤ x) :
    ContinuousAt (decayProfile C δ) x := by
  let lam := Real.exp (-2 * δ)
  have hlam : lam ≤ 1 := by
    dsimp [lam]
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hden : 0 < 1 + (1 - lam) * x / C := by
    have : 0 ≤ 1 - lam := sub_nonneg.mpr hlam
    positivity
  have hnum : ContinuousAt (fun z : ℝ => lam * z) x :=
    continuousAt_const.mul continuousAt_id
  have hdencont : ContinuousAt (fun z : ℝ => 1 + (1 - lam) * z / C) x := by
    fun_prop (disch := positivity)
  change ContinuousAt (fun z : ℝ => lam * z / (1 + (1 - lam) * z / C)) x
  exact hnum.div hdencont (ne_of_gt hden)

/-- The rational profile is bounded by its large-initial-production limit. -/
theorem decayProfile_le_cap {C δ x : ℝ} (hC : 0 < C) (hδ : 0 < δ)
    (hx : 0 ≤ x) : decayProfile C δ x ≤ decayCap C δ := by
  let lam := Real.exp (-2 * δ)
  let E := Real.exp (2 * δ)
  have hlamPos : 0 < lam := Real.exp_pos _
  have hlamLe : lam ≤ 1 := by
    dsimp [lam]
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by linarith)
  have hE : 0 < E - 1 := by
    dsimp [E]
    rw [← Real.exp_zero]
    exact sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))
  have hden : 0 < 1 + (1 - lam) * x / C := by positivity
  have hlamE : lam * E = 1 := by
    dsimp [lam, E]
    rw [← Real.exp_add, show -2 * δ + 2 * δ = 0 by ring, Real.exp_zero]
  unfold decayProfile decayCap
  apply (div_le_div_iff₀ hden hE).2
  have hnum : Real.exp (-2 * δ) * x * (Real.exp (2 * δ) - 1) ≤
      C * (1 + (1 - Real.exp (-2 * δ)) * x / C) := by
    calc
      Real.exp (-2 * δ) * x * (Real.exp (2 * δ) - 1) =
          x * (lam * E - lam) := by dsimp [lam, E]; ring
      _ = x * (1 - lam) := by rw [hlamE]
      _ ≤ C * (1 + (1 - Real.exp (-2 * δ)) * x / C) := by
        have hright : C * (1 + (1 - Real.exp (-2 * δ)) * x / C) =
            C + (1 - Real.exp (-2 * δ)) * x := by
          field_simp [ne_of_gt hC]
        rw [hright]
        nlinarith [hx, hC]
  exact hnum

/-- Positive initial production gives a strict improvement over the pure
exponential estimate whenever time advances. -/
theorem decayProfile_lt_exponential {C δ x : ℝ} (hC : 0 < C) (hδ : 0 < δ)
    (hx : 0 < x) : decayProfile C δ x < Real.exp (-2 * δ) * x := by
  have hlam : Real.exp (-2 * δ) < 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by linarith)
  have hden : 1 < 1 + (1 - Real.exp (-2 * δ)) * x / C := by
    have hprod : 0 < (1 - Real.exp (-2 * δ)) * x :=
      mul_pos (by linarith) hx
    have : 0 < (1 - Real.exp (-2 * δ)) * x / C := div_pos hprod hC
    linarith
  unfold decayProfile
  exact div_lt_self (mul_pos (Real.exp_pos _) hx) hden

/-- The cap is the actual limit of the profile as the finite starting value
tends to infinity. -/
theorem decayProfile_tendsto_atTop {C δ : ℝ} (hC : 0 < C) (hδ : 0 < δ) :
    Tendsto (decayProfile C δ) atTop (𝓝 (decayCap C δ)) := by
  let lam := Real.exp (-2 * δ)
  let E := Real.exp (2 * δ)
  let k := 1 - lam
  have hlamPos : 0 < lam := Real.exp_pos _
  have hlamLt : lam < 1 := by
    dsimp [lam]
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by linarith)
  have hk : 0 < k := by dsimp [k]; linarith
  have hE : 0 < E - 1 := by
    dsimp [E]
    rw [← Real.exp_zero]
    exact sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))
  have hlamE : lam * E = 1 := by
    dsimp [lam, E]
    rw [← Real.exp_add, show -2 * δ + 2 * δ = 0 by ring, Real.exp_zero]
  have hcap : lam * C / k = decayCap C δ := by
    unfold decayCap
    apply (div_eq_div_iff (ne_of_gt hk) (ne_of_gt hE)).2
    have hrel : lam * (E - 1) = k := by
      calc
        lam * (E - 1) = lam * E - lam := by ring
        _ = 1 - lam := by rw [hlamE]
        _ = k := by rfl
    calc
      lam * C * (E - 1) = C * (lam * (E - 1)) := by ring
      _ = C * k := by rw [hrel]
  have hden : Tendsto (fun x : ℝ => C * x⁻¹ + k) atTop (𝓝 k) := by
    simpa using (tendsto_inv_atTop_zero.const_mul C).add tendsto_const_nhds
  have halternate : Tendsto (fun x : ℝ => lam * C / (C * x⁻¹ + k)) atTop
      (𝓝 (lam * C / k)) := by
    exact tendsto_const_nhds.div hden (ne_of_gt hk)
  have heq : (decayProfile C δ) =ᶠ[atTop]
      (fun x : ℝ => lam * C / (C * x⁻¹ + k)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    unfold decayProfile
    dsimp [lam, k]
    field_simp [ne_of_gt hC, ne_of_gt hx]
  simpa [hcap] using Tendsto.congr' heq.symm halternate

/-- Pass the finite-start estimate through a sequence of smooth approximations.
The lower-semicontinuity hypothesis is exactly the endpoint liminf statement;
the starting values converge in the finite case. -/
theorem remove_smoothing_finite_start {C δ : ℝ} (hC : 0 < C)
    (hδ : 0 ≤ δ) (source : ENNReal) (hsource : source ≠ ⊤)
    (start endpt : ℕ → ℝ)
    (hsmooth : ∀ n, endpt n ≤ decayProfile C δ (start n))
    (hstart : Tendsto start atTop (𝓝 source.toReal))
    (target : ENNReal)
    (hlsc : target ≤ Filter.liminf (fun n => ENNReal.ofReal (endpt n)) atTop) :
    target ≤ extendedDecayProfile C δ source := by
  have hprofile : Tendsto (fun n => decayProfile C δ (start n)) atTop
      (𝓝 (decayProfile C δ source.toReal)) :=
    (decayProfile_continuousAt hC hδ ENNReal.toReal_nonneg).tendsto.comp hstart
  have hprofileENN : Tendsto
      (fun n => ENNReal.ofReal (decayProfile C δ (start n))) atTop
      (𝓝 (ENNReal.ofReal (decayProfile C δ source.toReal))) :=
    ENNReal.tendsto_ofReal hprofile
  have hpoint : ∀ n, ENNReal.ofReal (endpt n) ≤
      ENNReal.ofReal (decayProfile C δ (start n)) := fun n =>
    ENNReal.ofReal_le_ofReal (hsmooth n)
  have hlim : Filter.liminf (fun n => ENNReal.ofReal (endpt n)) atTop ≤
      ENNReal.ofReal (decayProfile C δ source.toReal) := by
    calc
      Filter.liminf (fun n => ENNReal.ofReal (endpt n)) atTop ≤
          Filter.liminf (fun n => ENNReal.ofReal (decayProfile C δ (start n))) atTop :=
        Filter.liminf_le_liminf (Filter.Eventually.of_forall hpoint)
      _ = ENNReal.ofReal (decayProfile C δ source.toReal) := hprofileENN.liminf_eq
  simpa [extendedDecayProfile, hsource] using hlsc.trans hlim

/-- If the initial production is infinite, every smooth profile is bounded by
the finite-time cap, so lower semicontinuity still gives a finite endpoint. -/
theorem remove_smoothing_infinite_start {C δ : ℝ} (hC : 0 < C)
    (hδ : 0 < δ) (source : ENNReal) (hsource : source = ⊤)
    (start endpt : ℕ → ℝ) (hstart_nonneg : ∀ n, 0 ≤ start n)
    (hsmooth : ∀ n, endpt n ≤ decayProfile C δ (start n))
    (target : ENNReal)
    (hlsc : target ≤ Filter.liminf (fun n => ENNReal.ofReal (endpt n)) atTop) :
    target ≤ extendedDecayProfile C δ source := by
  have hpoint : ∀ n, ENNReal.ofReal (endpt n) ≤ ENNReal.ofReal (decayCap C δ) := by
    intro n
    exact ENNReal.ofReal_le_ofReal ((hsmooth n).trans
      (decayProfile_le_cap hC hδ (hstart_nonneg n)))
  have hlim : Filter.liminf (fun n => ENNReal.ofReal (endpt n)) atTop ≤
      ENNReal.ofReal (decayCap C δ) :=
    Filter.liminf_le_of_frequently_le' (Filter.Frequently.of_forall hpoint)
  simpa [extendedDecayProfile, hsource, hδ] using hlsc.trans hlim

/-- Rescaling normalized production by mass squared commutes with the exact
decay profile, while the time interval is multiplied by the mass. -/
theorem mass_scaled_decayProfile {C m δ ys yt : ℝ} (hC : 0 < C) (hm : 0 < m)
    (hy : yt ≤ decayProfile C (m * δ) ys) :
    m ^ 2 * yt ≤ decayProfile (C * m ^ 2) (m * δ) (m ^ 2 * ys) := by
  have hm0 : m ≠ 0 := ne_of_gt hm
  calc
    m ^ 2 * yt ≤ m ^ 2 * decayProfile C (m * δ) ys :=
      mul_le_mul_of_nonneg_left hy (sq_nonneg m)
    _ = decayProfile (C * m ^ 2) (m * δ) (m ^ 2 * ys) := by
      unfold decayProfile
      field_simp [ne_of_gt hC, hm0]

theorem mass_scaled_decayCap {C m δ : ℝ} :
    m ^ 2 * decayCap C (m * δ) = decayCap (C * m ^ 2) (m * δ) := by
  unfold decayCap
  ring

/-- The paper's coefficient `128 d` scales to `128 d m²` in the unnormalized
production variable. -/
theorem landau_mass_scaled_decayProfile {d m δ ys yt : ℝ}
    (hd : 0 < d) (hm : 0 < m)
    (hy : yt ≤ decayProfile (128 * d) (m * δ) ys) :
    m ^ 2 * yt ≤ decayProfile (128 * d * m ^ 2) (m * δ) (m ^ 2 * ys) := by
  simpa [mul_assoc] using
    (mass_scaled_decayProfile (C := 128 * d) (by positivity) hm hy)

theorem landau_mass_scaled_decayCap {d m δ : ℝ} :
    m ^ 2 * decayCap (128 * d) (m * δ) =
      decayCap (128 * d * m ^ 2) (m * δ) := by
  simpa [mul_assoc] using (mass_scaled_decayCap (C := 128 * d) (m := m) (δ := δ))

private theorem ratio_lipschitzOn_nonneg {C : ℝ} (hC : 0 < C) :
    LipschitzOnWith (Real.toNNReal (1 / C)) (ratio C) (Ici 0) := by
  apply LipschitzOnWith.of_dist_le'
  intro x hx y hy
  have hx0 : 0 ≤ x := hx
  have hy0 : 0 ≤ y := hy
  have hdx : 0 < C + x := by linarith
  have hdy : 0 < C + y := by linarith
  have hden : 0 < (C + x) * (C + y) := mul_pos hdx hdy
  have hden_lower : C ^ 2 ≤ (C + x) * (C + y) := by nlinarith
  have hcoef : C / ((C + x) * (C + y)) ≤ 1 / C := by
    rw [div_le_iff₀ hden]
    field_simp
    nlinarith
  have hdiff : ratio C x - ratio C y = C * (x - y) / ((C + x) * (C + y)) := by
    simp only [ratio]
    field_simp
    ring
  rw [Real.dist_eq, Real.dist_eq, hdiff, abs_div, abs_mul, abs_of_pos hC,
    abs_of_pos hden]
  calc
    C * |x - y| / ((C + x) * (C + y)) =
        (C / ((C + x) * (C + y))) * |x - y| := by ring
    _ ≤ (1 / C) * |x - y| := mul_le_mul_of_nonneg_right hcoef (abs_nonneg _)
    _ = (1 / C) * dist x y := by rw [Real.dist_eq]

private theorem ratio_deriv_ae {a b C : ℝ} (hC : 0 < C) (y : ℝ → ℝ)
    (hy : AbsolutelyContinuousOnInterval y a b)
    (hyn : ∀ x ∈ uIcc a b, 0 ≤ y x)
    (hode : ∀ᵐ x, x ∈ uIcc a b →
      deriv y x + 2 * y x + 2 * y x ^ 2 / C ≤ 0) :
    (∀ x ∈ uIcc a b, 0 ≤ ratio C (y x)) ∧
      (∀ᵐ x, x ∈ uIcc a b →
        deriv (fun t => ratio C (y t)) x + 2 * ratio C (y x) ≤ 0) := by
  constructor
  · intro x hx
    have hx0 : 0 ≤ y x := hyn x hx
    have hpos : 0 < C + y x := by linarith
    exact div_nonneg hx0 hpos.le
  · filter_upwards [hy.ae_differentiableAt, hode] with x hdiff hode hx
    have hx0 : 0 ≤ y x := hyn x hx
    have hpos : 0 < C + y x := by nlinarith [hC, hyn x hx]
    have hden : C + y x ≠ 0 := ne_of_gt hpos
    have hy' : HasDerivAt y (deriv y x) x := hdiff hx |>.hasDerivAt
    have hden' : HasDerivAt (fun t => C + y t) (deriv y x) x := by
      convert (hasDerivAt_const x C).add hy' using 1
      simp
    have hquot := hy'.div hden' hden
    have hquot' : deriv (fun t => ratio C (y t)) x =
        C * deriv y x / (C + y x) ^ 2 := by
      have h := hquot.deriv
      change deriv (fun t => y t / (C + y t)) x = _ at h
      dsimp [ratio]
      rw [h]
      ring
    have hnum : C * deriv y x + 2 * y x * (C + y x) ≤ 0 := by
      have hmul := mul_nonpos_of_nonneg_of_nonpos hC.le (hode hx)
      have heq : C * (deriv y x + 2 * y x + 2 * y x ^ 2 / C) =
          C * deriv y x + 2 * y x * (C + y x) := by
        field_simp [ne_of_gt hC]
        ring
      rw [heq] at hmul
      exact hmul
    have hsquare : 0 < (C + y x) ^ 2 := sq_pos_of_pos (by linarith)
    have hsum : C * deriv y x / (C + y x) ^ 2 +
        2 * (y x / (C + y x)) =
          (C * deriv y x + 2 * y x * (C + y x)) / (C + y x) ^ 2 := by
      field_simp
    rw [hquot']
    dsimp [ratio]
    rw [hsum]
    exact div_nonpos_of_nonpos_of_nonneg hnum hsquare.le

/-- A.e. differential inequality, with only absolute continuity, gives the
exponential comparison after the bounded transform. -/
private theorem ratio_exponential_comparison {a b : ℝ} (hab : a ≤ b)
    (q : ℝ → ℝ)
    (hq : AbsolutelyContinuousOnInterval q a b)
    (hqode : ∀ᵐ x, x ∈ uIcc a b → deriv q x + 2 * q x ≤ 0) :
    q b ≤ Real.exp (-2 * (b - a)) * q a := by
  let r : ℝ → ℝ := fun t => Real.exp (2 * t) * q t
  have hexp : ContDiffOn ℝ 1 (fun t : ℝ => Real.exp (2 * t)) (uIcc a b) := by
    exact (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).contDiffOn
  have hr : AbsolutelyContinuousOnInterval r a b :=
    (hexp.absolutelyContinuousOnInterval).mul hq
  have hrderiv : ∀ᵐ x, x ∈ uIcc a b → deriv r x ≤ 0 := by
    filter_upwards [hq.ae_differentiableAt, hqode] with x hdiff hode hx
    have hq' : HasDerivAt q (deriv q x) x := hdiff hx |>.hasDerivAt
    have hinner : HasDerivAt (fun t : ℝ => 2 * t) 2 x := by
      convert (hasDerivAt_const x 2).mul (hasDerivAt_id x) using 1
      · funext t
        simp [mul_comm]
      · simp
    have hexp' : HasDerivAt (fun t : ℝ => Real.exp (2 * t))
        (2 * Real.exp (2 * x)) x := by
      simpa [Function.comp_def, mul_comm] using
        (Real.hasDerivAt_exp (2 * x)).comp x hinner
    have hprod := hexp'.mul hq'
    have hformula : deriv r x =
        Real.exp (2 * x) * (deriv q x + 2 * q x) := by
      have h := hprod.deriv
      change deriv (fun t : ℝ => Real.exp (2 * t) * q t) x = _ at h
      dsimp [r]
      rw [h]
      ring
    rw [hformula]
    exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt (Real.exp_pos _)) (hode hx)
  have hnegint : 0 ≤ ∫ x in a..b, -deriv r x := by
    apply intervalIntegral.integral_nonneg_of_ae_restrict hab
    apply (ae_restrict_iff' measurableSet_Icc).2
    filter_upwards [hrderiv] with x hx hxI
    exact neg_nonneg.mpr (hx (by simpa [uIcc_of_le hab] using hxI))
  have hFTC := hr.integral_deriv_eq_sub
  have hsub : r b - r a ≤ 0 := by
    rw [intervalIntegral.integral_neg, hFTC] at hnegint
    linarith
  have hprodle : Real.exp (2 * b) * q b ≤ Real.exp (2 * a) * q a := by
    dsimp [r] at hsub
    linarith
  have hexprel : Real.exp (2 * a) =
      Real.exp (-2 * (b - a)) * Real.exp (2 * b) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hpos : 0 < Real.exp (2 * b) := Real.exp_pos _
  have hmul : Real.exp (2 * b) * q b ≤
      Real.exp (2 * b) * (Real.exp (-2 * (b - a)) * q a) := by
    calc
      Real.exp (2 * b) * q b ≤ Real.exp (2 * a) * q a := hprodle
      _ = Real.exp (2 * b) * (Real.exp (-2 * (b - a)) * q a) := by
        calc
          _ = (Real.exp (-2 * (b - a)) * Real.exp (2 * b)) * q a := by
            rw [hexprel]
          _ = _ := by ring
  exact le_of_mul_le_mul_left hmul hpos

/-- The primitive of an integrable rate is absolutely continuous and
has that rate as its derivative almost everywhere, including intervals
whose left endpoint is the initial time. -/
theorem balance_derivative {a b : ℝ} (hab : a ≤ b) (y g : ℝ → ℝ)
    (hg : IntervalIntegrable g volume a b)
    (hbalance : ∀ x ∈ Icc a b, y x - y a = ∫ t in a..x, g t) :
    AbsolutelyContinuousOnInterval y a b ∧
      ∀ᵐ x, x ∈ Icc a b → deriv y x = g x := by
  have hF : AbsolutelyContinuousOnInterval (fun x => ∫ t in a..x, g t) a b :=
    hg.absolutelyContinuousOnInterval_intervalIntegral (by
      rw [uIcc_of_le hab]
      exact ⟨le_rfl, hab⟩)
  have hconst : AbsolutelyContinuousOnInterval (fun _ : ℝ => y a) a b :=
    (LipschitzWith.const (y a)).lipschitzOnWith.absolutelyContinuousOnInterval
  have hsum : AbsolutelyContinuousOnInterval
      (fun x => y a + ∫ t in a..x, g t) a b := hconst.add hF
  have hyac : AbsolutelyContinuousOnInterval y a b := by
    apply hsum.congr
    intro x hx
    have hx' : x ∈ Icc a b := by simpa [uIcc_of_le hab] using hx
    linarith [hbalance x hx']
  have hderiv : ∀ᵐ x, x ∈ Icc a b → deriv y x = g x := by
    have hFderiv := hg.ae_hasDerivAt_integral
    have hnotends : ∀ᵐ x : ℝ, x ≠ a ∧ x ≠ b := by
      filter_upwards [volume.ae_ne a, volume.ae_ne b] with x hxa hxb
      exact ⟨hxa, hxb⟩
    filter_upwards [hFderiv, hnotends] with x hx hne hxI
    have hxIcc : x ∈ Icc a b := by simpa only [uIcc_of_le hab] using hxI
    have hxoo : x ∈ Ioo a b := by
      rcases hxIcc with ⟨hax, hxb⟩
      exact ⟨lt_of_le_of_ne hax (Ne.symm hne.1), lt_of_le_of_ne hxb hne.2⟩
    have hprimitive := hx (by simpa only [uIcc_of_le hab] using hxI) a
      (by rw [uIcc_of_le hab]; exact ⟨le_rfl, hab⟩)
    have hsum' : HasDerivAt (fun t => y a + ∫ u in a..t, g u) (g x) x := by
      convert (hasDerivAt_const x (y a)).add hprimitive using 1
      simp
    have hEq : y =ᶠ[𝓝 x] (fun t => y a + ∫ u in a..t, g u) := by
      filter_upwards [Icc_mem_nhds hxoo.1 hxoo.2] with t ht
      have ht' : t ∈ Icc a b := ht
      linarith [hbalance t ht']
    exact (hsum'.congr_of_eventuallyEq hEq).deriv
  exact ⟨hyac,hderiv⟩

/-- The endpoint estimate from the integrated balance and the a.e. static
inequality. `g` is the real Lebesgue-integrable derivative of the production
functional on the interval (the role of `Φ` in (21)). -/
theorem integrated_balance_decay {a b C : ℝ} (hab : a ≤ b) (hC : 0 < C)
    (y g : ℝ → ℝ)
    (hg : IntervalIntegrable g volume a b)
    (hbalance : ∀ x ∈ Icc a b,
      y x - y a = ∫ t in a..x, g t)
    (hyn : ∀ x ∈ Icc a b, 0 ≤ y x)
    (hstatic : ∀ᵐ x, x ∈ Icc a b →
      g x + 2 * y x + 2 * y x ^ 2 / C ≤ 0) :
    y b ≤ decayProfile C (b - a) (y a) := by
  obtain ⟨hyac,hderiv⟩ := balance_derivative hab y g hg hbalance
  have hstatic' : ∀ᵐ x, x ∈ Icc a b →
      deriv y x + 2 * y x + 2 * y x ^ 2 / C ≤ 0 := by
    filter_upwards [hderiv, hstatic] with x hd hs hx
    rw [hd hx]
    exact hs hx
  have hstaticU : ∀ᵐ x, x ∈ uIcc a b →
      deriv y x + 2 * y x + 2 * y x ^ 2 / C ≤ 0 := by
    filter_upwards [hstatic'] with x hx hxI
    exact hx (by simpa [uIcc_of_le hab] using hxI)
  have hyn' : ∀ x ∈ uIcc a b, 0 ≤ y x := by
    intro x hx
    apply hyn
    simpa [uIcc_of_le hab] using hx
  have hratio := ratio_deriv_ae hC y hyac hyn' hstaticU
  have hqac : AbsolutelyContinuousOnInterval (fun x => ratio C (y x)) a b := by
    apply (ratio_lipschitzOn_nonneg hC).comp_absolutelyContinuousOnInterval
    · intro x hx
      exact hyn' x hx
    · exact hyac
  have hqbound := ratio_exponential_comparison hab
    (fun x => ratio C (y x)) hqac hratio.2
  have hqbound' : y b / (C + y b) ≤
      (Real.exp (-2 * (b - a)) * y a) / (C + y a) := by
    calc
      y b / (C + y b) = ratio C (y b) := by rfl
      _ ≤ Real.exp (-2 * (b - a)) * ratio C (y a) := hqbound
      _ = (Real.exp (-2 * (b - a)) * y a) / (C + y a) := by
        dsimp [ratio]
        ring
  have hqcross := (div_le_div_iff₀
    (by nlinarith [hC, hyn b (by exact ⟨hab, le_rfl⟩)])
    (by nlinarith [hC, hyn a (by exact ⟨le_rfl, hab⟩)])).mp hqbound'
  have hlamPos : 0 < Real.exp (-2 * (b - a)) := Real.exp_pos _
  have hlamLe : Real.exp (-2 * (b - a)) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hden : 0 < 1 + (1 - Real.exp (-2 * (b - a))) * y a / C := by
    have hy0 := hyn a (by exact ⟨le_rfl, hab⟩)
    positivity
  apply (le_div_iff₀ hden).2
  have hcross' : y b * (1 + (1 - Real.exp (-2 * (b - a))) * y a / C) ≤
      Real.exp (-2 * (b - a)) * y a := by
    have hyb := hyn b (by exact ⟨hab, le_rfl⟩)
    have hya := hyn a (by exact ⟨le_rfl, hab⟩)
    have h := hqcross
    have hnum : y b * (C + (1 - Real.exp (-2 * (b - a))) * y a) ≤
        Real.exp (-2 * (b - a)) * y a * C := by
      calc
        y b * (C + (1 - Real.exp (-2 * (b - a))) * y a) =
            y b * (C + y a) - Real.exp (-2 * (b - a)) * y a * y b := by ring
        _ ≤ Real.exp (-2 * (b - a)) * y a * (C + y b) -
            Real.exp (-2 * (b - a)) * y a * y b := by
          exact sub_le_sub_right h _
        _ = Real.exp (-2 * (b - a)) * y a * C := by ring
    field_simp [ne_of_gt hC]
    rw [show -(2 * (b - a)) = -2 * (b - a) by ring]
    exact hnum
  exact hcross'

end Landau.Dynamics
