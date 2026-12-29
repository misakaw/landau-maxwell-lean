module
public import Sharp.Chime29Pass
public import Sharp.Chime29Even
public import Sharp.Chime29Moment
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Chime
variable {d : ℕ}
variable {ρ : ℕ → Measure (Space d)} {k : Space d} {t : ℝ}
open HighLaw28 (phase)
open Landau.Sharp.Dual

/-- A single positive exponential moment, with polynomial moments handled separately. -/
def OneExpTail (μ : Measure (Space d)) : Prop :=
  ∃ a : ℝ, 0 < a ∧ Integrable (fun x : Space d => Real.exp (a * ‖x‖)) μ

theorem exp_memLp_two {μ : Measure (Space d)} {a b : ℝ}
    (he : Integrable (fun x : Space d => Real.exp (a*‖x‖)) μ)
    (hscale : 2*b ≤ a) :
    MemLp (fun x : Space d => Real.exp (b * ‖x‖)) 2 μ := by
  have hsq : Integrable (fun x : Space d => (Real.exp (b * ‖x‖))^2) μ := by
    have heq : (fun x : Space d => (Real.exp (b * ‖x‖))^2) =
        fun x => Real.exp ((2*b)*‖x‖) := by
      funext x
      rw [pow_two,← Real.exp_add]
      congr 1
      ring
    rw [heq]
    exact he.mono' (by fun_prop) (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_right hscale (norm_nonneg _))
  exact (memLp_two_iff_integrable_sq (by fun_prop)).2 hsq

theorem poly_memLp_two {μ : Measure (Space d)} (h : Moments μ)
    {n : ℕ} {p : Space d → ℝ} (hp : Poly n p) : MemLp p 2 μ := by
  exact (memLp_two_iff_integrable_sq hp.smooth.continuous.aestronglyMeasurable).2
    (h (hp.pow 2))

theorem poly_mul_small_exp_integrable {μ : Measure (Space d)}
    (hm : Moments μ) {n : ℕ} {p : Space d → ℝ}
    (hp : Poly n p) {b : ℝ} (hsmall : ∃ a, 0 < a ∧
      Integrable (fun x : Space d => Real.exp (a*‖x‖)) μ ∧ 2*b ≤ a) :
    Integrable (fun x => p x * Real.exp (b*‖x‖)) μ := by
  obtain ⟨a,ha,he,hab⟩ := hsmall
  have hp2 : MemLp p 2 μ := poly_memLp_two hm hp
  have he2 : MemLp (fun x : Space d => Real.exp (b*‖x‖)) 2 μ := by
    have hsq : Integrable (fun x : Space d => (Real.exp (b*‖x‖))^2) μ := by
      have heq : (fun x : Space d => (Real.exp (b*‖x‖))^2) =
          fun x => Real.exp ((2*b)*‖x‖) := by
        funext x
        rw [pow_two,← Real.exp_add]
        congr 1
        ring
      rw [heq]
      exact he.mono' (by fun_prop) (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        apply Real.exp_le_exp.mpr
        exact mul_le_mul_of_nonneg_right hab (norm_nonneg _))
    exact (memLp_two_iff_integrable_sq (by fun_prop)).2 hsq
  exact hp2.integrable_mul he2

def weightedBound (p : Space d → ℝ) (k : Space d) (c : ℝ) (n : ℕ)
    (x : Space d) : ℝ := (1+(p x)^2) * bound n (c*phase k x)

theorem weightedBound_poly {n r : ℕ} {p : Space d → ℝ}
    (hp : Poly n p) (k : Space d) (c : ℝ) : Poly (n*2 + orderAt r+1)
      (weightedBound p k c r) := by
  have hconst : Poly 0 (fun _ : Space d => (1:ℝ)) := Poly.const 0 1
  have hpsq : Poly (n*2) (fun x : Space d => (p x)^2) := hp.pow 2
  have hweight : Poly (max 0 (n*2)) (fun x : Space d => 1+(p x)^2) :=
    (hconst.mono (Nat.le_max_left _ _)).add (hpsq.mono (Nat.le_max_right _ _))
  have hphase : Poly 1 (fun x : Space d => c*phase k x) :=
    (GradDense28.phase_poly k).smul c
  have hpower : Poly (orderAt r+1) (fun x : Space d =>
      (c*phase k x)^(orderAt r+1)) := by
    simpa only [one_mul] using hphase.pow (orderAt r+1)
  have hprod := hweight.mul hpower
  have heq : weightedBound p k c r = fun x =>
      (((orderAt r).factorial : ℝ)⁻¹) * ((1+(p x)^2) * (c*phase k x)^(orderAt r+1)) := by
    funext x
    dsimp [weightedBound]
    rw [bound_eq, ← mul_div_assoc, ← pow_succ', even_pow]
    field_simp
  rw [heq]
  have hfinal : Poly (max 0 (n*2) + orderAt r+1)
      (fun x => (((orderAt r).factorial : ℝ)⁻¹) * ((1+(p x)^2) *
        (c*phase k x)^(orderAt r+1))) := hprod.smul _
  exact hfinal.mono (by omega)

theorem weighted_remainder_zero {μ : Measure (Space d)} [IsProbabilityMeasure μ]
    (hm : Moments μ) {n : ℕ} {p : Space d → ℝ} (hp : Poly n p)
    (k : Space d) (c : ℝ)
    (hsmall : ∃ a, 0 < a ∧ Integrable (fun x : Space d => Real.exp (a*‖x‖)) μ ∧
      4 * |c| * (∑ i, |k i|) ≤ a) :
    Tendsto (fun n => ∫ x, weightedBound p k c n x ∂μ) atTop (𝓝 0) := by
  obtain ⟨a,ha,he,hs⟩ := hsmall
  let g : Space d → ℝ := fun x => (1+(p x)^2)*Real.exp (2 * |c*phase k x|)
  have hpsq : MemLp (fun x : Space d => (p x)^2) 2 μ :=
    poly_memLp_two hm (hp.pow 2)
  have hone : MemLp (fun _ : Space d => (1:ℝ)) 2 μ := memLp_const 1
  have hweight : MemLp (fun x : Space d => 1+(p x)^2) 2 μ := by
    change MemLp (fun x : Space d => (fun _ : Space d => (1:ℝ)) x + (p x)^2) 2 μ
    exact hone.add hpsq
  have hexp : MemLp (fun x : Space d => Real.exp (2 * |c*phase k x|)) 2 μ := by
    have hdom : ∀ x, Real.exp (2 * |c*phase k x|) ≤
        Real.exp ((a/2)*‖x‖) := by
      intro x
      apply Real.exp_le_exp.mpr
      have hphase := GradDense28.phase_abs_le k x
      have hk : 2 * |c*phase k x| ≤ (a/2)*‖x‖ := by
        calc
          2 * |c*phase k x| = 2 * |c| * |phase k x| := by rw [abs_mul]; ring
          _ ≤ 2 * |c| * ((∑ i, |k i|)*‖x‖) := by
            exact mul_le_mul_of_nonneg_left hphase (by positivity)
          _ = (2 * |c| * (∑ i, |k i|))*‖x‖ := by ring
          _ ≤ (a/2)*‖x‖ := by
            have hcoef : 2 * |c| * (∑ i, |k i|) ≤ a/2 := by nlinarith [hs]
            exact mul_le_mul_of_nonneg_right hcoef (norm_nonneg _)
      exact hk
    have hhalf : MemLp (fun x : Space d => Real.exp ((a/2)*‖x‖)) 2 μ :=
      exp_memLp_two he (by nlinarith [ha])
    have htargetcont : Continuous (fun x : Space d => Real.exp (2*|c*phase k x|)) := by
      exact Real.continuous_exp.comp (continuous_const.mul
        (continuous_abs.comp (continuous_const.mul (HighLaw28.phase_smooth k).continuous)))
    exact hhalf.mono' htargetcont.aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact hdom x)
  have hdomInt : Integrable g μ := by
    change Integrable (fun x => (1+(p x)^2)*Real.exp (2*|c*phase k x|)) μ
    exact hweight.integrable_mul hexp
  have hpmeas : AEStronglyMeasurable p μ := hp.smooth.continuous.aestronglyMeasurable
  have hkmeas : AEStronglyMeasurable (phase k) μ :=
    (HighLaw28.phase_smooth k).continuous.aestronglyMeasurable
  have hgameas : AEStronglyMeasurable g μ := by
    have hpcont := hp.smooth.continuous
    have hkcont := (HighLaw28.phase_smooth k).continuous
    have hcont : Continuous (fun x => (1+(p x)^2)*Real.exp (2*|c*phase k x|)) := by
      fun_prop
    exact hcont.aestronglyMeasurable
  have hmeas : ∀ m, AEStronglyMeasurable (fun x => weightedBound p k c m x) μ := by
    intro m
    have hpcont := hp.smooth.continuous
    have hkcont := (HighLaw28.phase_smooth k).continuous
    have hbcont : Continuous (bound m) := by
      unfold bound orderAt
      fun_prop
    have hcont : Continuous (fun x => weightedBound p k c m x) := by
      dsimp [weightedBound]
      exact (continuous_const.add (hpcont.pow 2)).mul
        (hbcont.comp (continuous_const.mul hkcont))
    exact hcont.aestronglyMeasurable
  have hle : ∀ m, ∀ᵐ x ∂μ, ‖weightedBound p k c m x‖ ≤ g x := by
    intro m
    filter_upwards [] with x
    change |(1+(p x)^2) * bound m (c*phase k x)| ≤ g x
    have hb : 0 ≤ bound m (c*phase k x) := by
      rw [bound_eq]
      positivity
    have hw : 0 ≤ 1+(p x)^2 := by positivity
    rw [abs_of_nonneg (mul_nonneg hw hb)]
    dsimp [weightedBound, g]
    exact mul_le_mul_of_nonneg_left (bound_exp _ _) hw
  have hzero : ∀ x, Tendsto (fun m => weightedBound p k c m x) atTop (𝓝 0) := by
    intro x
    have hb := bound_tendsto (c*phase k x)
    simpa [weightedBound, mul_zero] using hb.const_mul (1+(p x)^2)
  rw [← integral_zero (μ:=μ) (G:=ℝ)]
  exact tendsto_integral_of_dominated_convergence g hmeas hdomInt hle
    (ae_of_all _ hzero)

def weightedMoment (μ : Measure (Space d)) (p : Space d → ℝ)
    (k : Space d) (t : ℝ) : ℂ :=
  ∫ x, (p x : ℂ) * Complex.exp (Complex.I * (t*phase k x)) ∂μ

theorem weightedMoment_integrable {μ : Measure (Space d)} {n : ℕ}
    (hm : Moments μ) {p : Space d → ℝ} (hp : Poly n p) (k : Space d) (t : ℝ) :
    Integrable (fun x => (p x : ℂ)*Complex.exp (Complex.I*(t*phase k x))) μ := by
  have hpi : Integrable p μ := hm hp
  have hmeas : AEStronglyMeasurable
      (fun x => (p x : ℂ)*Complex.exp (Complex.I*(t*phase k x))) μ := by
    have hpcont := hp.smooth.continuous
    have hkcont := (HighLaw28.phase_smooth k).continuous
    fun_prop
  apply hpi.norm.mono' hmeas
  filter_upwards [] with x
  simp [Complex.norm_exp]

theorem Converges.weightedMoment_zero {μ : Measure (Space d)}
    (h : Converges ρ μ)
    {n : ℕ} {p : Space d → ℝ} (hp : Poly n p) :
    Tendsto (fun i => weightedMoment (ρ i) p k 0) atTop
      (𝓝 (weightedMoment μ p k 0)) := by
  have hreal := h hp
  have hc := Complex.continuous_ofReal.continuousAt.tendsto.comp hreal
  have hEq (ν : Measure (Space d)) :
      weightedMoment ν p k 0 = (∫ x, p x ∂ν : ℝ) := by
    have hfun : (fun x => (p x : ℂ)*Complex.exp (Complex.I*(0*phase k x))) =
        fun x => (p x : ℂ) := by funext x; simp
    calc
      weightedMoment ν p k 0 = ∫ x, (p x : ℂ) ∂ν := by
        unfold weightedMoment
        exact congrArg (fun f : Space d → ℂ => ∫ x, f x ∂ν) hfun
      _ = (∫ x, p x ∂ν : ℝ) := integral_complex_ofReal
  have hlim : weightedMoment μ p k 0 = (∫ x, p x ∂μ : ℝ) := hEq μ
  have hweighted : Tendsto (fun i => weightedMoment (ρ i) p k 0) atTop
      (𝓝 (∫ x, p x ∂μ : ℝ)) := hc.congr' (Filter.Eventually.of_forall fun i =>
        (hEq (ρ i)).symm)
  simpa [hlim] using hweighted

def weightedPower (p : Space d → ℝ) (k : Space d) (c : ℝ) (j : ℕ) :
    Space d → ℝ := fun x => p x * (c*phase k x)^j

theorem weightedPower_poly {n j : ℕ} {p : Space d → ℝ}
    (hp : Poly n p) (k : Space d) (c : ℝ) :
    Poly (n+j) (weightedPower p k c j) := by
  have hphase : Poly 1 (fun x : Space d => c*phase k x) :=
    (GradDense28.phase_poly k).smul c
  have hpow : Poly j (fun x : Space d => (c*phase k x)^j) := by
    simpa only [one_mul] using hphase.pow j
  exact hp.mul hpow

def weightedSeries (μ : Measure (Space d)) (p : Space d → ℝ)
    (k : Space d) (t c : ℝ) (r : ℕ) : ℂ :=
  ∑ j ∈ Finset.range (orderAt r+1), coeff j *
    weightedMoment μ (weightedPower p k c j) k t

def weightedTaylorIntegral (μ : Measure (Space d)) (p : Space d → ℝ)
    (k : Space d) (t c : ℝ) (r : ℕ) : ℂ :=
  ∫ x, (p x : ℂ)*Complex.exp (Complex.I*(t*phase k x))*
    polyExp (orderAt r) (c*phase k x) ∂μ

theorem weightedTaylor_eq_series {μ : Measure (Space d)}
    (hm : Moments μ) {n : ℕ} {p : Space d → ℝ} (hp : Poly n p)
    (c : ℝ) (r : ℕ) :
    weightedTaylorIntegral μ p k t c r = weightedSeries μ p k t c r := by
  let s : Finset ℕ := Finset.range (orderAt r+1)
  let term : ℕ → Space d → ℂ := fun j x =>
    coeff j * ((weightedPower p k c j x : ℝ) : ℂ) *
      Complex.exp (Complex.I*(t*phase k x))
  have hterm : ∀ j ∈ s, Integrable (term j) μ := by
    intro j hj
    have h := weightedMoment_integrable hm (weightedPower_poly (j:=j) hp k c) k t
    convert h.const_mul (coeff j) using 1
    ext x
    simp [term, weightedPower]
    ring
  have hEq : (fun x => (p x : ℂ)*Complex.exp (Complex.I*(t*phase k x))*
      polyExp (orderAt r) (c*phase k x)) = fun x => ∑ j ∈ s, term j x := by
    funext x
    simp [s, polyExp, term, weightedPower, Finset.mul_sum, mul_assoc, mul_comm]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  unfold weightedTaylorIntegral weightedSeries
  rw [integral_congr_ae (ae_of_all _ fun x => congrFun hEq x), integral_finsetSum _ hterm]
  apply Finset.sum_congr rfl
  intro j hj
  have heqterm : term j = fun x => coeff j *
      (((weightedPower p k c j x : ℝ) : ℂ)*Complex.exp (Complex.I*(t*phase k x))) := by
    funext x
    simp [term]
    ring
  rw [heqterm, integral_const_mul]
  rfl

theorem weightedTaylor_integrable {μ : Measure (Space d)}
    (hm : Moments μ) {n : ℕ} {p : Space d → ℝ} (hp : Poly n p)
    (c : ℝ) (r : ℕ) : Integrable
      (fun x => (p x : ℂ)*Complex.exp (Complex.I*(t*phase k x))*
        polyExp (orderAt r) (c*phase k x)) μ := by
  let s : Finset ℕ := Finset.range (orderAt r+1)
  let term : ℕ → Space d → ℂ := fun j x =>
    coeff j * ((weightedPower p k c j x : ℝ) : ℂ) *
      Complex.exp (Complex.I*(t*phase k x))
  have hterm : ∀ j ∈ s, Integrable (term j) μ := by
    intro j hj
    have h := weightedMoment_integrable hm (weightedPower_poly (j:=j) hp k c) k t
    convert h.const_mul (coeff j) using 1
    ext x
    simp [term, weightedPower]
    ring
  have hEq : (fun x => (p x : ℂ)*Complex.exp (Complex.I*(t*phase k x))*
      polyExp (orderAt r) (c*phase k x)) = fun x => ∑ j ∈ s, term j x := by
    funext x
    simp [s, polyExp, term, weightedPower, Finset.mul_sum, mul_assoc, mul_comm]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  have hsum : Integrable (fun x => ∑ j ∈ s, term j x) μ :=
    integrable_finsetSum _ hterm
  exact hsum.congr (ae_of_all _ fun x => (congrFun hEq x).symm)

theorem weightedMoment_step_bound {μ : Measure (Space d)}
    (hm : Moments μ) {n : ℕ} {p : Space d → ℝ} (hp : Poly n p)
    (c : ℝ) (r : ℕ) :
    ‖weightedMoment μ p k (t+c)-weightedTaylorIntegral μ p k t c r‖ ≤
      ∫ x, weightedBound p k c r x ∂μ := by
  have h1 := weightedMoment_integrable hm hp k (t+c)
  have h1' : Integrable (fun x => (p x : ℂ)*Complex.exp
      (Complex.I*(((t:ℂ)+(c:ℂ))*phase k x))) μ := by
    simpa only [Complex.ofReal_add] using h1
  have h2 := weightedTaylor_integrable (k:=k) (t:=t) hm hp c r
  have hbound : Integrable (weightedBound p k c r) μ := hm (weightedBound_poly hp k c)
  have hleft : weightedMoment μ p k (t+c) =
      ∫ x, (p x : ℂ)*Complex.exp (Complex.I*(((t:ℂ)+(c:ℂ))*phase k x)) ∂μ := by
    unfold weightedMoment
    congr 1
    funext x
    simp only [Complex.ofReal_add]
  rw [hleft, weightedTaylorIntegral, ← integral_sub h1' h2]
  calc
    ‖∫ x, (p x : ℂ)*Complex.exp (Complex.I*(((t:ℂ)+(c:ℂ))*phase k x)) -
        (p x : ℂ)*Complex.exp (Complex.I*(t*phase k x))*polyExp (orderAt r) (c*phase k x) ∂μ‖
        ≤ ∫ x, ‖(p x : ℂ)*Complex.exp (Complex.I*((t+c)*phase k x)) -
          (p x : ℂ)*Complex.exp (Complex.I*(t*phase k x))*polyExp (orderAt r) (c*phase k x)‖ ∂μ :=
            norm_integral_le_integral_norm _
    _ ≤ ∫ x, weightedBound p k c r x ∂μ := by
      have hpoint : ∀ x, ‖(p x : ℂ)*Complex.exp (Complex.I*(((t:ℂ)+(c:ℂ))*phase k x)) -
          (p x : ℂ)*Complex.exp (Complex.I*(t*phase k x))*polyExp (orderAt r) (c*phase k x)‖ ≤
          weightedBound p k c r x := by
        intro x
        have hx : Complex.exp (Complex.I*((t+c)*phase k x)) =
            Complex.exp (Complex.I*(t*phase k x))*Complex.exp (Complex.I*(c*phase k x)) := by
          rw [← Complex.exp_add]
          congr 1
          ring
        rw [hx]
        have hpabs : |p x| ≤ 1+(p x)^2 := by
          nlinarith [sq_nonneg (|p x|-(1/2:ℝ)), sq_abs (p x)]
        have hTaylor : ‖Complex.exp (Complex.I*(c*phase k x))-polyExp (orderAt r) (c*phase k x)‖ ≤
            bound r (c*phase k x) := by
          simpa only [Complex.ofReal_mul] using (bound_point r (c*phase k x))
        calc
          ‖(p x : ℂ)*(Complex.exp (Complex.I*(t*phase k x))*
              Complex.exp (Complex.I*(c*phase k x))) -
              (p x : ℂ)*Complex.exp (Complex.I*(t*phase k x))*polyExp (orderAt r) (c*phase k x)‖
              = ‖(p x : ℂ)*Complex.exp (Complex.I*(t*phase k x))*
                (Complex.exp (Complex.I*(c*phase k x))-polyExp (orderAt r) (c*phase k x))‖ := by
                congr 1
                ring
          _ = |p x| * ‖Complex.exp (Complex.I*(c*phase k x))-polyExp (orderAt r) (c*phase k x)‖ := by
                simp [Complex.norm_exp]
          _ ≤ (1+(p x)^2)*bound r (c*phase k x) :=
            mul_le_mul hpabs hTaylor (norm_nonneg _) (by positivity)
          _ = weightedBound p k c r x := by rfl
      exact integral_mono (h1'.sub h2).norm hbound (fun x => hpoint x)

theorem weightedSeries_tendsto_pre {μ : Measure (Space d)}
    (hprev : ∀ ⦃n⦄ ⦃p : Space d → ℝ⦄, Poly n p →
      Tendsto (fun i => weightedMoment (ρ i) p k t) atTop
        (𝓝 (weightedMoment μ p k t)))
    {n : ℕ} {p : Space d → ℝ} (hp : Poly n p) (c : ℝ) (r : ℕ) :
    Tendsto (fun i => weightedSeries (ρ i) p k t c r) atTop
      (𝓝 (weightedSeries μ p k t c r)) := by
  unfold weightedSeries
  exact tendsto_finsetSum _ fun j hj =>
    (hprev (weightedPower_poly (j:=j) hp k c)).const_mul (coeff j)

theorem Converges.weightedMoment_add {μ : Measure (Space d)}
    [IsProbabilityMeasure μ] (hconv : Converges ρ μ) (hmμ : Moments μ)
    (hmρ : ∀ i, Moments (ρ i)) (c : ℝ)
    (hsmall : ∃ a, 0 < a ∧ Integrable (fun x : Space d => Real.exp (a*‖x‖)) μ ∧
      4 * |c| * (∑ i, |k i|) ≤ a)
    (hprev : ∀ ⦃n⦄ ⦃p : Space d → ℝ⦄, Poly n p →
      Tendsto (fun i => weightedMoment (ρ i) p k t) atTop
        (𝓝 (weightedMoment μ p k t)))
    {n : ℕ} {p : Space d → ℝ} (hp : Poly n p) :
    Tendsto (fun i => weightedMoment (ρ i) p k (t+c)) atTop
      (𝓝 (weightedMoment μ p k (t+c))) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hrem := weighted_remainder_zero hmμ hp k c hsmall
  have hremSmall := hrem.eventually (gt_mem_nhds (show 0 < ε/4 by positivity))
  obtain ⟨r,hr⟩ := hremSmall.exists
  let S : ℕ → ℂ := fun i => weightedSeries (ρ i) p k t c r
  let E : ℕ → ℝ := fun i => ∫ x, weightedBound p k c r x ∂(ρ i)
  let Eμ : ℝ := ∫ x, weightedBound p k c r x ∂μ
  have hS : Tendsto S atTop (𝓝 (weightedSeries μ p k t c r)) := by
    simpa [S] using weightedSeries_tendsto_pre hprev hp c r
  have hE : Tendsto E atTop (𝓝 Eμ) := by
    simpa [E, Eμ] using hconv (weightedBound_poly hp k c)
  have hμbound : dist (weightedMoment μ p k (t+c)) (weightedSeries μ p k t c r) ≤ Eμ := by
    simpa [dist_eq_norm, Eμ, weightedTaylor_eq_series hmμ hp c r] using
      (weightedMoment_step_bound hmμ hp c r)
  have hA (i : ℕ) : dist (weightedMoment (ρ i) p k (t+c)) (S i) ≤ E i := by
    simpa [dist_eq_norm, S, E, weightedTaylor_eq_series (hmρ i) hp c r] using
      (weightedMoment_step_bound (hmρ i) hp c r)
  have htarget : dist (weightedSeries μ p k t c r) (weightedMoment μ p k (t+c)) < ε/4 := by
    have hbound : Eμ < ε/4 := by simpa [Eμ] using hr
    simpa [dist_comm] using hμbound.trans_lt hbound
  have hSnear : ∀ᶠ i in atTop,
      dist (S i) (weightedSeries μ p k t c r) < ε/4 := by
    have := hS.eventually (Metric.ball_mem_nhds _ (by positivity : (0:ℝ)<ε/4))
    filter_upwards [this] with i hi
    simpa [Metric.mem_ball, dist_comm] using hi
  have hEnear : ∀ᶠ i in atTop, E i < Eμ+ε/4 := by
    have := hE.eventually (Metric.ball_mem_nhds _ (by positivity : (0:ℝ)<ε/4))
    filter_upwards [this] with i hi
    have hi' : |E i-Eμ| < ε/4 := by simpa [Metric.mem_ball, Real.dist_eq] using hi
    linarith [abs_sub_lt_iff.mp hi']
  filter_upwards [hSnear,hEnear] with i hiS hiE
  have htri := dist_triangle (weightedMoment (ρ i) p k (t+c)) (S i)
    (weightedMoment μ p k (t+c))
  have htri' : dist (weightedMoment (ρ i) p k (t+c))
      (weightedMoment μ p k (t+c)) ≤ dist (weightedMoment (ρ i) p k (t+c)) (S i) +
        dist (S i) (weightedMoment μ p k (t+c)) := htri
  have htriS := dist_triangle (S i) (weightedSeries μ p k t c r)
    (weightedMoment μ p k (t+c))
  have hsum : dist (weightedMoment (ρ i) p k (t+c))
      (weightedMoment μ p k (t+c)) < ε := by
    have hmid : dist (S i) (weightedMoment μ p k (t+c)) < ε/2 := by
      calc
        dist (S i) (weightedMoment μ p k (t+c)) ≤
            dist (S i) (weightedSeries μ p k t c r) +
              dist (weightedSeries μ p k t c r) (weightedMoment μ p k (t+c)) := htriS
        _ < ε/2 := by
          have hh := add_lt_add hiS htarget
          nlinarith
    have hfirst := hA i
    linarith [htri', hfirst, hiE, hmid]
  simpa [Metric.mem_ball, dist_comm] using hsum

theorem Converges.characteristic_one_exp {μ : Measure (Space d)}
    [IsProbabilityMeasure μ] (hconv : Converges ρ μ)
    (hmμ : Moments μ) (hmρ : ∀ i, Moments (ρ i)) (ht : OneExpTail μ)
    (k : Space d) :
    Tendsto (fun i => coordinateCharFun (ρ i) k) atTop
      (𝓝 (coordinateCharFun μ k)) := by
  obtain ⟨a,ha,he⟩ := ht
  let K : ℝ := ∑ i, |k i|
  obtain ⟨m,hm⟩ := exists_nat_gt (4*K/a)
  have hmcast : 4*K/a < (m:ℝ) := by exact_mod_cast hm
  have hratio : 0 ≤ 4*K/a := by positivity
  have hmpos : 0 < (m:ℝ) := lt_of_le_of_lt hratio hmcast
  let c : ℝ := (m:ℝ)⁻¹
  have hcpos : 0 < c := by dsimp [c]; positivity
  have hbudget : 4 * |c| * K ≤ a := by
    rw [abs_of_pos hcpos]
    have hmul : 4*K < (m:ℝ)*a := (div_lt_iff₀ ha).mp hmcast
    calc
      4*(m:ℝ)⁻¹*K = (4*K)/(m:ℝ) := by field_simp
      _ ≤ a := (div_le_iff₀ hmpos).2 (by nlinarith [hmul])
  have hsmall : ∃ b, 0 < b ∧ Integrable (fun x : Space d => Real.exp (b*‖x‖)) μ ∧
      4 * |c| * (∑ i, |k i|) ≤ b := ⟨a,ha,he,by simpa [K] using hbudget⟩
  have hprop : ∀ j : ℕ, ∀ ⦃n⦄ ⦃p : Space d → ℝ⦄, Poly n p →
      Tendsto (fun i => weightedMoment (ρ i) p k ((j:ℝ)*c)) atTop
        (𝓝 (weightedMoment μ p k ((j:ℝ)*c))) := by
    intro j
    induction j with
    | zero =>
      intro n p hp
      simpa using hconv.weightedMoment_zero (k:=k) (n:=n) (p:=p) hp
    | succ j ih =>
      intro n p hp
      have hnext := hconv.weightedMoment_add hmμ hmρ c hsmall ih hp
      simpa only [Nat.cast_succ, Nat.cast_add, one_mul, add_mul] using hnext
  have hmc : (m:ℝ)*c=1 := by
    dsimp [c]
    field_simp [ne_of_gt hmpos]
  have hone : Poly 0 (fun _ : Space d => (1:ℝ)) := Poly.const 0 1
  have hw := hprop m hone
  have heq (ν : Measure (Space d)) :
      weightedMoment ν (fun _ : Space d => (1:ℝ)) k 1 = coordinateCharFun ν k := by
    rw [weightedMoment, coordinateCharFun_eq_integral]
    congr 1
    funext x
    simp
  have hseq : ∀ i, coordinateCharFun (ρ i) k = weightedMoment (ρ i)
      (fun _ : Space d => (1:ℝ)) k ((m:ℝ)*c) := by
    intro i
    rw [← heq (ρ i), hmc]
  have hlim : coordinateCharFun μ k = weightedMoment μ
      (fun _ : Space d => (1:ℝ)) k ((m:ℝ)*c) := by
    rw [← heq μ, hmc]
  have hwseq : Tendsto (fun i => coordinateCharFun (ρ i) k) atTop
      (𝓝 (weightedMoment μ (fun _ : Space d => (1:ℝ)) k ((m:ℝ)*c))) :=
    hw.congr' (Filter.Eventually.of_forall fun i => (hseq i).symm)
  simpa [hlim] using hwseq

theorem Converges.weak_one_exp {μ : Measure (Space d)} [IsProbabilityMeasure μ]
    (h : Converges ρ μ) (hmμ : Moments μ) (ht : OneExpTail μ)
    (ha : ∀ᶠ i in atTop, IsProbabilityMeasure (ρ i) ∧ Moments (ρ i))
    (φ : Space d → ℝ) (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    Tendsto (fun n => pairing (ρ n) φ) atTop (𝓝 (pairing μ φ)) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 ha
  let σ : ℕ → Measure (Space d) := fun n => ρ (n+N)
  have hσ : Converges σ μ := by
    intro m f hf
    simpa only [σ, Function.comp_def] using (h hf).comp (tendsto_add_atTop_nat N)
  have hpσ : ∀ n, IsProbabilityMeasure (σ n) := by
    intro n
    exact (hN (n+N) (Nat.le_add_left N n)).1
  have hmσ : ∀ n, Moments (σ n) := by
    intro n
    exact (hN (n+N) (Nat.le_add_left N n)).2
  have hcf : ∀ k : Space d,
      Tendsto (fun n => coordinateCharFun (σ n) k) atTop
        (𝓝 (coordinateCharFun μ k)) := by
    intro k
    exact Converges.characteristic_one_exp hσ hmμ hmσ ht k
  have hσweak : Tendsto (fun n => pairing (σ n) φ) atTop (𝓝 (pairing μ φ)) :=
    coordinateCharFun_tendsto_pairing σ μ hpσ inferInstance hcf φ hφ hc
  apply (tendsto_add_atTop_iff_nat N).mp
  simpa [σ] using hσweak

theorem moments_eq_of_one_exp {μ ν : Measure (Space d)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Moments μ) (hν : Moments ν)
    (htν : OneExpTail ν)
    (hmom : ∀ ⦃n : ℕ⦄ ⦃p : Space d → ℝ⦄, Poly n p →
      (∫ x, p x ∂μ) = ∫ x, p x ∂ν) : μ = ν := by
  have hconv : Converges (fun _ : ℕ => μ) ν := by
    intro n p hp
    rw [← hmom hp]
    exact tendsto_const_nhds
  have hcf : ∀ k : Space d,
      Tendsto (fun _ : ℕ => coordinateCharFun μ k) atTop
        (𝓝 (coordinateCharFun ν k)) := by
    intro k
    exact Converges.characteristic_one_exp hconv hν (fun _ => hμ) htν k
  have hchar : charFun (μ.map (WithLp.toLp 2)) = charFun (ν.map (WithLp.toLp 2)) := by
    funext ξ
    simpa [coordinateCharFun] using hcf (WithLp.ofLp ξ)
  have hmap : μ.map (WithLp.toLp 2) = ν.map (WithLp.toLp 2) :=
    Measure.ext_of_charFun hchar
  have hEmb : MeasurableEmbedding (WithLp.toLp 2 : Space d → WithLp 2 (Space d)) := by
    apply MeasurableEmbedding.of_measurable_inverse
    · exact (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).measurable
    · rw [Set.range_eq_univ.mpr fun x => ⟨WithLp.ofLp x, rfl⟩]
      exact MeasurableSet.univ
    · exact (PiLp.continuous_ofLp 2 (fun _ : Fin d => ℝ)).measurable
    · intro x
      rfl
  exact (MeasurableEmbedding.map_injective hEmb) hmap

theorem weightedSeries_tendsto {μ : Measure (Space d)}
    (hprev : ∀ ⦃n⦄ ⦃p : Space d → ℝ⦄, Poly n p →
      Tendsto (fun i => weightedMoment (ρ i) p k t) atTop
        (𝓝 (weightedMoment μ p k t)))
    {n : ℕ} {p : Space d → ℝ} (hp : Poly n p) (c : ℝ) (r : ℕ) :
    Tendsto (fun i => weightedSeries (ρ i) p k t c r) atTop
      (𝓝 (weightedSeries μ p k t c r)) := by
  unfold weightedSeries
  exact tendsto_finsetSum _ fun j hj =>
    (hprev (weightedPower_poly hp k c)).const_mul (coeff j)

end Chime
end
end Landau.Sharp
