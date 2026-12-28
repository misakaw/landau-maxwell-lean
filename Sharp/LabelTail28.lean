module

public import Landau.EntropyContinuity
public import Landau.AtomBV
public import Landau.PowerControl

@[expose] public section

/-!
# A moment-priced entropy bound for label tails

A power bound controls the positive part of `f log f`.  Pricing the negative
part against `ε |x|² f` leaves a Gaussian remainder whose integral is independent
of both the density and its second-moment bound.
-/

namespace Landau.Velocity

open MeasureTheory
open scoped ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000

variable {d : ℕ}

/-- Explicit constant in the entropy estimate.  It depends on the dimension,
`p`, `C`, and `ε`, and not on `f` or `M`. -/
def labelTailEntropyConstant (p C ε : ℝ) : ℝ :=
  (p - 1)⁻¹ * C + ∫ x : Space d, entropyGaussian (d := d) ε⁻¹ x

theorem EntropyControl.label_tail_entropy_bound
    {f : Space d → ℝ} {p C M ε : ℝ}
    (h : EntropyControl f p C M) (hp : 1 < p) (hε : 0 < ε) :
    |∫ x, entropyIntegrand f x| ≤ labelTailEntropyConstant (d := d) p C ε + ε * M := by
  have hEntropy : Integrable (entropyIntegrand f) := h.integrable_entropy hp
  have hGauss : Integrable (entropyGaussian (d := d) ε⁻¹) :=
    entropyGaussian_integrable (d := d) (inv_pos.mpr hε)
  have hdom : Integrable (fun x : Space d =>
      (p - 1)⁻¹ * f x^p + ε * (r2 x * f x) + entropyGaussian (d := d) ε⁻¹ x) := by
    exact ((h.power.integrable.const_mul (p - 1)⁻¹).add
      (h.second_moment.const_mul ε)).add hGauss
  have hpoint : ∀ᵐ x ∂volume,
      ‖entropyIntegrand f x‖ ≤
        (p - 1)⁻¹ * f x^p + ε * (r2 x * f x) + entropyGaussian (d := d) ε⁻¹ x := by
    filter_upwards with x
    change |f x * Real.log (f x)| ≤ _
    have hb := entropy_abs_control (h.nonneg x) hp (mul_nonneg hε.le (r2_nonneg x))
    have heq : Real.exp (-(ε * r2 x) - 1) = entropyGaussian (d := d) ε⁻¹ x := by
      rw [entropyGaussian]
      congr 1
      have he : ε ≠ 0 := ne_of_gt hε
      field_simp [he]
    simpa [heq, mul_assoc] using hb
  have hint := integral_mono_ae hEntropy.norm hdom hpoint
  let A : Space d → ℝ := fun x => (p - 1)⁻¹ * f x^p
  let E : Space d → ℝ := fun x => ε * (r2 x * f x)
  let G : Space d → ℝ := fun x => entropyGaussian (d := d) ε⁻¹ x
  have hA : Integrable A := h.power.integrable.const_mul (p - 1)⁻¹
  have hE : Integrable E := h.second_moment.const_mul ε
  have hG : Integrable G := hGauss
  have hAeq : (∫ x, A x) = (p - 1)⁻¹ * (∫ x, f x^p) := by
    dsimp [A]
    exact integral_const_mul _ _
  have hEeq : (∫ x, E x) = ε * (∫ x, r2 x * f x) := by
    dsimp [E]
    exact integral_const_mul _ _
  have hcalc : (∫ x, A x + E x + G x) =
      (p - 1)⁻¹ * (∫ x, f x^p) + ε * (∫ x, r2 x * f x) + ∫ x, G x := by
    calc
      (∫ x, (A x + E x) + G x) = (∫ x, A x + E x) + ∫ x, G x :=
        integral_add (hA.add hE) hG
      _ = (∫ x, A x) + (∫ x, E x) + ∫ x, G x := by
        rw [integral_add hA hE]
      _ = _ := by rw [hAeq, hEeq]
  calc
    |∫ x, entropyIntegrand f x| = ‖∫ x, entropyIntegrand f x‖ := by rw [Real.norm_eq_abs]
    _ ≤ ∫ x, ‖entropyIntegrand f x‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ x : Space d,
        (p - 1)⁻¹ * f x^p + ε * (r2 x * f x) + entropyGaussian (d := d) ε⁻¹ x := hint
    _ = (p - 1)⁻¹ * (∫ x, f x^p) + ε * (∫ x, r2 x * f x) +
        ∫ x, entropyGaussian (d := d) ε⁻¹ x := hcalc
    _ ≤ (p - 1)⁻¹ * C + ε * M +
        ∫ x, entropyGaussian (d := d) ε⁻¹ x := by
      gcongr
      · exact h.power.bound
      · exact h.second_moment_bound
    _ = labelTailEntropyConstant (d := d) p C ε + ε * M := by
      simp [labelTailEntropyConstant, add_assoc, add_comm]

end
end Landau.Velocity






namespace Landau.Velocity.Atom

open MeasureTheory Set Filter Topology Walk
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {d : ℕ} {u : Space d → ℝ} {σ : Measure (Space d)}

/-- A prepared normalized density has an integrable scaled score, with the
scaled Fisher information paying for its total variation. -/
theorem prepared_scaled_score_bound [IsProbabilityMeasure (law u)]
    (hu : Prepared u) (a : ℝ) (i : Fin d) :
    Integrable (fun x => a * D i (densityOf u) x) ∧
      (∫ x, |a * D i (densityOf u) x|) ≤ 1 + a^2 * info u i := by
  have he : D i (densityOf u) = fun x => Real.exp (u x) * D i u x := by
    funext x
    exact D_exp i x hu.smooth
  have hw := ((Mean.const (μ := law u) 1).add
    ((mean_pair (hu.score i) (hu.score i)).scale (a^2))).to_volume hu.smooth.continuous
  have hx (x : Space d) :
      |Real.exp (u x) * (a * D i u x)| ≤
        Real.exp (u x) * (1 + a^2 * (D i u x * D i u x)) := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    exact abs_le.mpr ⟨by nlinarith [sq_nonneg (a * D i u x + 1)],
      by nlinarith [sq_nonneg (a * D i u x - 1)]⟩
  have hi := hw.integrable.mono'
    (hu.smooth.continuous.rexp.mul (continuous_const.mul
      (smooth_D i hu.smooth).continuous)).aestronglyMeasurable
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hx x)
  simp only [he, mul_left_comm a (Real.exp _)]
  refine ⟨hi, (integral_mono hi.abs hw.integrable hx).trans ?_⟩
  rw [hw.value]
  rfl

/-- Diagonal atom rescaling preserves the BV bound when the physical Fisher
information is priced by the square of the atom width. -/
theorem prepared_profile_bv [IsProbabilityMeasure (law u)]
    (hu : Prepared u) (z : Space d) (h : ℝ) (hh : 0 < h) (B : ℝ)
    (hinfo : ∀ i, width σ h i ^ 2 * info u i ≤ B) :
    BVBound (profile σ z h (densityOf u)) (1 + B) := by
  have hmass : (∫ x, densityOf u x) = 1 := by
    calc
      (∫ x, densityOf u x) = ∫ x, (1:ℝ) ∂law u := by
        rw [law_integral hu.smooth]
        simp [densityOf]
      _ = 1 := by simp
  have hdensity : Density (densityOf u) := by
    refine ⟨?_, fun x => (Real.exp_pos (u x)).le⟩
    have hconst : Integrable (fun _ : Space d => (1:ℝ)) (law u) := integrable_const 1
    have hi := (law_integrable hu.smooth).mp hconst
    change Integrable (fun x => Real.exp (u x))
    simpa only [mul_one] using hi
  have hρsmooth : ContDiff ℝ ∞ (densityOf u) := by
    change ContDiff ℝ ∞ (fun x => Real.exp (u x))
    exact hu.smooth.exp
  have hprofile_smooth : ContDiff ℝ ∞ (profile σ z h (densityOf u)) := by
    unfold profile
    fun_prop
  refine ⟨profile_density σ z hh hdensity, hprofile_smooth, ?_, ?_, ?_⟩
  · rw [profile_mass σ z hh, hmass]

  · intro i
    rw [derivative_profile σ z h hρsmooth]
    exact profile_integrable σ z hh
      (f := fun x => width σ h i * D i (densityOf u) x)
      (prepared_scaled_score_bound hu (width σ h i) i).1
  · intro i
    rw [derivative_profile σ z h hρsmooth, profile_abs σ z hh]
    exact (prepared_scaled_score_bound hu (width σ h i) i).2.trans
      (by linarith [hinfo i])

end
end Landau.Velocity.Atom
