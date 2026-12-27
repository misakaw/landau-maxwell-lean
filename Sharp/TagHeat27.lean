module
public import Sharp.FisherClock
public import Landau.WalkLaw
public import Landau.SmoothedPDE

@[expose] public section

/-! Residual Maxwell equation for the tagged heat representation.

For delta = 0 the tagged solution with prescribed coefficient is obtained by
adding an isotropic Gaussian of width `bandClock` to the residual walk whose
coefficient is `thermalFactor * diffusivity`.  This file formalizes the
residual walk independently of the smoothing/intertwining argument.
-/

namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

variable {d : ℕ} {δ t : ℝ} {M : ℝ → Fin d → ℝ}

/-- The nonnegative diffusion left after subtracting the clock's isotropic
contribution.  At `δ = 0` this is exactly `R(t) diffusivity(μ)`. -/
def tagResidual (μ : Measure (Space d)) (δ t : ℝ) (i : Fin d) : ℝ :=
  thermalFactor d t * (diffusivity μ i - δ)

theorem tagResidual_cont (μ : Measure (Space d)) (δ : ℝ) (i : Fin d) :
    Continuous (fun t => tagResidual μ δ t i) := by
  unfold tagResidual thermalFactor relaxationRate
  fun_prop

theorem tagResidual_nonneg (μ : Measure (Space d)) (_hμ : Standard μ)
    (hδ : ∀ i, δ ≤ diffusivity μ i) (i : Fin d) (t : ℝ) :
    0 ≤ tagResidual μ δ t i := by
  unfold tagResidual
  exact mul_nonneg (thermalFactor_pos d t).le (sub_nonneg.mpr (hδ i))

theorem tagResidual_le_two (μ : Measure (Space d)) (hμ : Standard μ)
    (hd : 2 ≤ d) (hδ : 0 ≤ δ) (i : Fin d) (t : ℝ) (ht : 0 ≤ t) :
    tagResidual μ δ t i ≤ 2 := by
  have hR := thermalFactor_le hd ht
  have hdiff0 := hμ.diffusivity_nonneg hd i
  have hdiag := hμ.toSecondMoments.diag_nonneg i
  have hdiff2 : diffusivity μ i ≤ 2 := by
    unfold diffusivity order
    have hdR : (2:ℝ) ≤ (d:ℝ) := by exact_mod_cast hd
    have hd1 : 0 < (d:ℝ)-1 := by linarith
    rw [div_le_iff₀ hd1]
    nlinarith [hdiag]
  unfold tagResidual
  calc
    thermalFactor d t * (diffusivity μ i - δ) ≤
        thermalFactor d t * diffusivity μ i := by
      exact mul_le_mul_of_nonneg_left (by linarith) (thermalFactor_pos d t).le
    _ ≤ 2 := by nlinarith

theorem prescribed_eq_residual_add_clock (μ : Measure (Space d)) (δ t : ℝ)
    (i : Fin d) :
    prescribed μ t i = tagResidual μ δ t i +
      (1 - (1-δ)*thermalFactor d t) := by
  unfold prescribed tagResidual
  ring

theorem bandClock_plus_half_derivative (hd : 2 ≤ d) (δ t : ℝ) :
    (1 - (1-δ)*thermalFactor d t) =
      bandClock d δ t + (deriv (bandClock d δ) t)/2 := by
  have hb := bandClock_hasDerivAt hd (δ := δ) t
  rw [hb.deriv]
  ring

theorem tagResidual_eq_prescribed_sub_clock (μ : Measure (Space d)) (δ t : ℝ)
    (i : Fin d) :
    tagResidual μ δ t i = prescribed μ t i -
      (1 - (1-δ)*thermalFactor d t) := by
  rw [prescribed_eq_residual_add_clock]
  ring

theorem generator_add_isotropic (hd : 2 ≤ d) (M : Fin d → ℝ) (a : ℝ)
    {f : Space d → ℝ} (hf : ContDiff ℝ ∞ f) (x : Space d) :
    generator (weights M (order d)) f x + a * (∑ i, D i (D i f) x) =
      generator (weights (fun i => M i + a) (order d)) f x := by
  rw [generator_expansion M x hd hf, generator_expansion (fun i => M i+a) x hd hf]
  simp only [Finset.sum_add_distrib,add_mul]
  have hdiag (N : Fin d → ℝ) (i : Fin d) :
      (∑ j, (if i = j then N i else 0) * D i (D j f) x) =
        N i * D i (D i f) x := by
    rw [Finset.sum_eq_single i (fun j _ hji => by
      by_cases hij : i = j
      · exact False.elim (hji hij.symm)
      · simp [hij]) (by simp)]
    simp
  have hMdiag :
      (∑ i, ∑ j, (if i = j then M i else 0) * D i (D j f) x) =
        ∑ i, M i * D i (D i f) x := by
    apply Finset.sum_congr rfl
    intro i hi
    exact hdiag M i
  have hMad :
      (∑ i, ∑ j, (if i = j then M i+a else 0) * D i (D j f) x) =
        ∑ i, (M i+a) * D i (D i f) x := by
    apply Finset.sum_congr rfl
    intro i hi
    exact hdiag (fun j => M j+a) i
  have hsum : (∑ i, M i * D i (D i f) x) + a * (∑ i, D i (D i f) x) =
      ∑ i, (M i+a) * D i (D i f) x := by
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [hMdiag,hMad]
  linarith [hsum]

theorem tagHeat_coeff (hd : 2 ≤ d) (μ : Measure (Space d)) (δ t : ℝ) :
    (fun i => smoothedCoeff (tagResidual μ δ t) 1 (bandClock d δ t) i +
        deriv (bandClock d δ) t / 2) = prescribed μ t := by
  funext i
  simp only [smoothedCoeff,one_pow,one_mul]
  rw [tagResidual_eq_prescribed_sub_clock,bandClock_plus_half_derivative hd]
  ring

theorem tagHeat_generator (hd : 2 ≤ d) (μ : Measure (Space d)) (δ t : ℝ)
    {f : Space d → ℝ} (hf : ContDiff ℝ ∞ f) (x : Space d) :
    generator (weights (smoothedCoeff (tagResidual μ δ t) 1 (bandClock d δ t))
      (order d)) f x +
      (deriv (bandClock d δ) t / 2) * (∑ i, D i (D i f) x) =
        generator (weights (prescribed μ t) (order d)) f x := by
  rw [← tagHeat_coeff hd μ δ t]
  exact generator_add_isotropic hd
    (smoothedCoeff (tagResidual μ δ t) 1 (bandClock d δ t))
    (deriv (bandClock d δ) t / 2) hf x

theorem tagHeat_kernel_generator (hd : 2 ≤ d) (μ : Measure (Space d)) (δ t : ℝ)
    (hb : 0 < bandClock d δ t) (x y : Space d) :
    backward (tagResidual μ δ t) (kernel 1 (bandClock d δ t) x) y +
      (deriv (bandClock d δ) t / 2) *
        (∑ i, D i (D i (fun z => kernel 1 (bandClock d δ t) z y)) x) =
      generator (weights (prescribed μ t) (order d))
        (fun z => kernel 1 (bandClock d δ t) z y) x := by
  rw [kernel_identity (M := tagResidual μ δ t) (r := 1)
    (s := bandClock d δ t) (x := x) (y := y) hb]
  exact tagHeat_generator hd μ δ t (smooth_kernel_left y 1 (bandClock d δ t)) x

variable {μ : Measure (Space d)}

/-- The finite-noise covariance only uses coordinatewise nonnegativity, not a
unit-trace normalization. -/
theorem tagResidual_noise_covariance (m : Fin d → ℝ) (hd : 2 ≤ d)
    (hm : ∀ i, 0 ≤ m i) (x : Space d) (i j : Fin d) :
    (∑ a, maxwellNoise (fun _ => m) a 0 x i *
        maxwellNoise (fun _ => m) a 0 x j) =
      2 * count d * (tensor x i j + if i = j then m i else 0) := by
  have hc := count_nonneg d
  have hq := order_pos hd
  have hx (k : Fin d) :
      maxwellNoise (fun _ => m) (.inl k) 0 x i *
        maxwellNoise (fun _ => m) (.inl k) 0 x j =
      2*count d * m k * e k i * e k j := by
    simp only [maxwellNoise,Pi.smul_apply,smul_eq_mul]
    rw [show ∀ a b c d : ℝ, a*b*c*(a*b*d) = a^2*b^2*c*d by intros; ring,
      Real.sq_sqrt (by positivity),Real.sq_sqrt (hm k)]
  have hy (k l : Fin d) :
      maxwellNoise (fun _ => m) (.inr (k,l)) 0 x i *
        maxwellNoise (fun _ => m) (.inr (k,l)) 0 x j =
      count d / order d * (spinVec k l x i * spinVec k l x j) := by
    simp only [maxwellNoise,Pi.smul_apply,smul_eq_mul]
    rw [mul_mul_mul_comm,← sq,Real.sq_sqrt (by positivity)]
  rw [channels]
  simp_rw [hx,hy,← Finset.mul_sum]
  rw [spin_product]
  simp only [e,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true,tensor]
  by_cases hij : i = j
  · subst j
    simp only [ite_true]
    ring
  · simp only [hij,Ne.symm hij,ite_false]
    ring

/-- Pointwise generator identification for a coefficient field that is merely
nonnegative. -/
theorem tagResidual_op (hd : 2 ≤ d) (hM : ∀ i, Continuous (fun t => M t i))
    (hMt : ∀ i, 0 ≤ M t i) {φ : Space d → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    (maxwellSystem M hM).op t φ = backward (M t) φ := by
  have : NeZero d := ⟨by omega⟩
  have hn := count_pos d
  funext x
  have hb : Walk.along φ x ((-2:ℝ) • x) = -2 * ∑ i, x i * D i φ x := by
    simp only [Walk.along,Pi.smul_apply,smul_eq_mul,mul_assoc,Finset.mul_sum]
  let V := fun a => maxwellNoise M a t x
  have hs : (∑ a, (∑ i, V a i * Walk.along (D i φ) x (V a)) / 2) =
      count d * (∑ i, ∑ j, (tensor x i j + if i = j then M t i else 0) *
        D i (D j φ) x) := by
    simp only [Walk.along,Finset.mul_sum,← mul_assoc,← Finset.sum_div]
    rw [Finset.sum_comm,Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm,Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_mul,D_comm i j x hφ]
    unfold V
    have hnoise (a : Channel d) :
        maxwellNoise M a t x = maxwellNoise (fun _ => M t) a 0 x := by
      cases a <;> rfl
    simp_rw [hnoise]
    rw [tagResidual_noise_covariance (M t) hd hMt x i j]
    ring
  rw [backward_expansion _ _ hd hφ]
  simp only [System.op,action_zero,uniform_add,uniform_const]
  change Walk.along φ x ((-2:ℝ) • x) +
    (count d)⁻¹ * (∑ a, (∑ i, V a i * Walk.along (D i φ) x (V a)) / 2) = _
  rw [hs,inv_mul_cancel_left₀ hn.ne',hb]
  ring

/-- A globally bounded nonnegative coefficient field gives the same walk
control estimate as the normalized case. -/
theorem tagResidual_controlled (hd : 2 ≤ d) (hM : ∀ i, Continuous (fun t => M t i))
    (hM0 : ∀ t, 0 ≤ t → ∀ i, 0 ≤ M t i)
    (hMB : ∀ t, 0 ≤ t → ∀ i, M t i ≤ 2) :
    (maxwellSystem M hM).Controlled := by
  intro T _
  have hc := count_nonneg d
  have hq := order_pos hd
  have hp : 0 ≤ count d / order d := by positivity
  let K : ℝ := max 4 (max (4*count d) (4*(count d/order d)))
  refine ⟨K,⟨by positivity,?_,?_⟩⟩
  · intro x
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) (weight_pos x).le)
    change r2 ((-2:ℝ) • x) ≤ _
    rw [r2_smul,weight]
    linarith
  · rintro (i | ⟨i,j⟩) u hu x
    · refine le_trans ?_ (mul_le_mul_of_nonneg_right
        ((le_max_left _ _).trans (le_max_right _ _)) (weight_pos x).le)
      change r2 (maxwellNoise M (.inl i) u x) ≤ _
      rw [maxwellNoise,r2_smul,basis_r2,mul_pow,Real.sq_sqrt (by positivity),
        Real.sq_sqrt (hM0 u hu.1 i),mul_one]
      have hcoef : 2*count d*M u i ≤ 4*count d := by
        calc
          2*count d*M u i ≤ 2*count d*2 :=
            mul_le_mul_of_nonneg_left (hMB u hu.1 i) (by positivity)
          _ = 4*count d := by ring
      calc
        2*count d*M u i ≤ 4*count d := hcoef
        _ ≤ 4*count d*weight x :=
          le_mul_of_one_le_right (by positivity) (weight_ge x)
    · refine le_trans ?_ (mul_le_mul_of_nonneg_right
        ((le_max_right _ _).trans (le_max_right _ _)) (weight_pos x).le)
      change r2 (maxwellNoise M (.inr (i,j)) u x) ≤ _
      rw [maxwellNoise,r2_smul,Real.sq_sqrt hp,weight]
      linarith only [mul_le_mul_of_nonneg_left (spinVec_bound x i j) hp,hp]

theorem tagResidual_linear_solution [NeZero d] (hd : 2 ≤ d)
    (hM : ∀ i, Continuous (fun t => M t i))
    (hM0 : ∀ t, 0 ≤ t → ∀ i, 0 ≤ M t i)
    (hMB : ∀ t, 0 ≤ t → ∀ i, M t i ≤ 2) (z : Space d) :
    LinearLaw M ((maxwellSystem M hM).curve (Measure.dirac z) 1) := by
  have hC := tagResidual_controlled hd hM hM0 hMB
  have hstart : SecondMoments (Measure.dirac z) := dirac_second z
  exact hC.linearLaw hstart zero_lt_one hd (fun t ht φ hφ =>
    tagResidual_op hd hM (fun i => hM0 t ht i) hφ)

/-- The residual branch required by the tag-heat construction. -/
def tagResidualSystem (μ : Measure (Space d)) (δ : ℝ) : System d :=
  maxwellSystem (tagResidual μ δ) (tagResidual_cont μ δ)

theorem tagResidualSystem_linear_solution [NeZero d] (hμ : Standard μ) (hd : 2 ≤ d)
    (hδ0 : 0 ≤ δ) (hδ : ∀ i, δ ≤ diffusivity μ i) (z : Space d) :
    LinearLaw (tagResidual μ δ)
      ((tagResidualSystem μ δ).curve (Measure.dirac z) 1) := by
  apply tagResidual_linear_solution hd (tagResidual_cont μ δ)
  · intro t ht i
    exact tagResidual_nonneg μ hμ hδ i t
  · intro t ht i
    exact tagResidual_le_two μ hμ hd hδ0 i t ht

theorem bandClock_pos_of_pos (hd : 2 ≤ d) {δ t : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (ht : 0 < t) :
    0 < bandClock d δ t := by
  have hs := scale_range ht
  have hfactor : 0 < scale t + δ * Real.exp (-2*t) :=
    add_pos_of_pos_of_nonneg hs.1 (mul_nonneg hδ0 (Real.exp_pos _).le)
  exact (mul_pos hs.1 hfactor).trans_le (bandClock_lower hd hδ0 hδ1 ht.le)

/-- Residual tagged branch before adding the clock heat. -/
def tagResidualCurve [NeZero d] (μ : Measure (Space d)) (δ : ℝ) (z : Space d) :
    Curve d := (tagResidualSystem μ δ).curve (Measure.dirac z) 1

/-- Positive-time isotropic Gaussian convolution of the residual tagged branch,
with the original point mass at time zero. -/
def tagHeatBranch [NeZero d] (μ : Measure (Space d)) (δ : ℝ) (z : Space d) :
    Curve d := fun t =>
      if 0 < t then
        law (logMix (tagResidualCurve μ δ z t) 1 (bandClock d δ t))
      else Measure.dirac z

theorem tagHeatBranch_zero [NeZero d] (μ : Measure (Space d)) (δ : ℝ) (z : Space d) :
    tagHeatBranch μ δ z 0 = Measure.dirac z := by
  simp [tagHeatBranch]

theorem tagHeatBranch_positive [NeZero d] (μ : Measure (Space d)) (δ : ℝ) (z : Space d)
    {t : ℝ} (ht : 0 < t) :
    tagHeatBranch μ δ z t =
      law (logMix (tagResidualCurve μ δ z t) 1 (bandClock d δ t)) := by
  simp [tagHeatBranch, ht]

theorem tagHeatBranch_prob [NeZero d] (hμ : Standard μ) (hd : 2 ≤ d)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hδ : ∀ i, δ ≤ diffusivity μ i)
    (z : Space d) {t : ℝ} (ht : 0 < t) :
    IsProbabilityMeasure (tagHeatBranch μ δ z t) := by
  rw [tagHeatBranch_positive μ δ z ht]
  have hR : LinearLaw (tagResidual μ δ) (tagResidualCurve μ δ z) :=
    tagResidualSystem_linear_solution hμ hd hδ0 hδ z
  have := hR.prob t ht.le
  exact prob_logMix (tagResidualCurve μ δ z t) 1
    (bandClock_pos_of_pos hd hδ0 hδ1 ht)

theorem tagHeatBranch_second [NeZero d] (hμ : Standard μ) (hd : 2 ≤ d)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hδ : ∀ i, δ ≤ diffusivity μ i)
    (z : Space d) {t : ℝ} (ht : 0 < t) :
    SecondMoments (tagHeatBranch μ δ z t) := by
  rw [tagHeatBranch_positive μ δ z ht]
  have hR : LinearLaw (tagResidual μ δ) (tagResidualCurve μ δ z) :=
    tagResidualSystem_linear_solution hμ hd hδ0 hδ z
  have := hR.prob t ht.le
  exact (hR.second t ht.le).mixed_moments 1 (bandClock_pos_of_pos hd hδ0 hδ1 ht)

#print axioms tagResidual_eq_prescribed_sub_clock
#print axioms bandClock_plus_half_derivative
#print axioms tagHeat_generator
#print axioms tagHeat_kernel_generator
#print axioms tagResidualSystem_linear_solution

end
end Landau.Sharp
