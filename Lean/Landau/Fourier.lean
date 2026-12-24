module

public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section

/-!
# Fourier-mode estimate for the planar Landau--Maxwell argument

`coeff` below is an actual integer-indexed family of complex radial profiles.  The radial
variable is allowed to be any countable index set: a weighted radial integral can be represented
by a sum over its atoms, and all of the estimates only use nonnegative sums and Cauchy--Schwarz.
The mode identities at the end record the frequency bookkeeping used in the polar Fourier proof.
-/

namespace Landau.Fourier

open scoped BigOperators
open MeasureTheory
noncomputable section



/-- A single complex mode pairing is controlled by the product of the two mode magnitudes. -/
theorem scalar_mode_pairing (w : ℝ) (x y : ℂ) (hw : 0 ≤ w) :
    |(w * (x * star y)).re| ≤ w * ‖x‖ * ‖y‖ := by
  have h := Complex.abs_re_le_norm (w * (x * star y))
  simpa [Complex.norm_mul, Complex.norm_real, Complex.norm_conj, abs_of_nonneg hw,
    mul_assoc, mul_left_comm, mul_comm] using h

/-- The exceptional `(-1,1)` pair is absorbed by the two first-harmonic terms in `B`. -/
theorem first_harmonic_pairing (w x y : ℝ) (hw : 0 ≤ w) :
    4 * w * x * y ≤ 2 * w * (x ^ 2 + y ^ 2) := by
  have hxy : 0 ≤ (x - y) ^ 2 := sq_nonneg (x - y)
  nlinarith

/-- Hölder at exponents `(2,2)` for nonnegative, square-summable mode amplitudes.

This is the integration/summation step used after pairing the angular frequencies.  In an
integral formulation, the index type can be the product of the high-mode set and the radial
measure space, with `tsum` replaced by the corresponding integral. -/
theorem annular_pairing_cauchy {ι : Type*} (u v : ι → ℝ)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (hu2 : Summable fun i => u i ^ 2) (hv2 : Summable fun i => v i ^ 2) :
    ∑' i, u i * v i ≤ Real.sqrt ((∑' i, u i ^ 2) * (∑' i, v i ^ 2)) := by
  have hu2' : Summable fun i => u i ^ (2 : ℝ) := by
    simpa [Real.rpow_natCast] using hu2
  have hv2' : Summable fun i => v i ^ (2 : ℝ) := by
    simpa [Real.rpow_natCast] using hv2
  have h := Real.inner_le_Lp_mul_Lq_tsum_of_nonneg
    (p := (2 : ℝ)) (q := (2 : ℝ))
    (Real.holderConjugate_iff.mpr (by norm_num)) hu hv hu2' hv2'
  have hu' : 0 ≤ ∑' i, u i ^ 2 := tsum_nonneg fun i => sq_nonneg (u i)
  have hv' : 0 ≤ ∑' i, v i ^ 2 := tsum_nonneg fun i => sq_nonneg (v i)
  have huS : (∑' i, u i ^ (2 : ℝ)) = ∑' i, u i ^ 2 := by
    apply tsum_congr
    intro i
    simp
  have hvS : (∑' i, v i ^ (2 : ℝ)) = ∑' i, v i ^ 2 := by
    apply tsum_congr
    intro i
    simp
  rw [huS, hvS] at h
  calc
    ∑' i, u i * v i ≤ Real.sqrt (∑' i, u i ^ 2) * Real.sqrt (∑' i, v i ^ 2) := by
      simpa only [Real.sqrt_eq_rpow] using h
    _ = Real.sqrt ((∑' i, u i ^ 2) * (∑' i, v i ^ 2)) := by
      symm
      exact Real.sqrt_mul hu' _

/-- The radial integral form of Cauchy--Schwarz. This is the continuous-measure counterpart of
`annular_pairing_cauchy`; it is stated for actual `MemLp` functions rather than an atomic measure. -/
theorem integral_pairing_cauchy {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (u v : α → ℝ) (hu : 0 ≤ᵐ[μ] u) (hv : 0 ≤ᵐ[μ] v)
    (hu2 : MemLp u 2 μ) (hv2 : MemLp v 2 μ) :
    MeasureTheory.integral μ (fun x : α => u x * v x) ≤
      Real.sqrt ((MeasureTheory.integral μ (fun x : α => u x ^ 2)) *
        (MeasureTheory.integral μ (fun x : α => v x ^ 2))) := by
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg
    (μ := μ) (p := (2 : ℝ)) (q := (2 : ℝ))
    (Real.holderConjugate_iff.mpr (by norm_num)) hu hv
    (by simpa using hu2) (by simpa using hv2)
  have huI : 0 ≤ ∫ x, u x ^ 2 ∂μ :=
    integral_nonneg_of_ae (Filter.Eventually.of_forall (fun x => sq_nonneg (u x)))
  have hvI : 0 ≤ ∫ x, v x ^ 2 ∂μ :=
    integral_nonneg_of_ae (Filter.Eventually.of_forall (fun x => sq_nonneg (v x)))
  have huPow : (∫ x, u x ^ 2 ∂μ) = (∫ x, u x ^ (2 : ℝ) ∂μ) := by
    apply integral_congr_ae
    filter_upwards [] with x
    exact (Real.rpow_natCast (u x) 2).symm
  have hvPow : (∫ x, v x ^ 2 ∂μ) = (∫ x, v x ^ (2 : ℝ) ∂μ) := by
    apply integral_congr_ae
    filter_upwards [] with x
    exact (Real.rpow_natCast (v x) 2).symm
  calc
    ∫ x, u x * v x ∂μ ≤
        (∫ x, u x ^ (2 : ℝ) ∂μ) ^ (1 / 2) *
          (∫ x, v x ^ (2 : ℝ) ∂μ) ^ (1 / 2) := h
    _ = Real.sqrt ((∫ x, u x ^ 2 ∂μ) * (∫ x, v x ^ 2 ∂μ)) := by
      rw [← huPow, ← hvPow]
      simpa only [Real.sqrt_eq_rpow] using
        (Real.sqrt_mul huI (∫ x, v x ^ 2 ∂μ)).symm

/-- The radial coefficient hypotheses needed for the continuous-measure version. Each profile
and its radially weighted version is genuinely in `L²(μ)`; the remaining integrability fields
make the displayed spectral integrals ordinary finite Bochner integrals. -/
structure RadialDomain {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (c : ℤ → α → ℂ) (w : α → ℝ) : Prop where
  weight_nonneg : 0 ≤ᵐ[μ] w
  profile_l2 : ∀ n, MemLp (fun r => ‖c n r‖) 2 μ
  weighted_l2 : ∀ n, MemLp (fun r => w r * ‖c n r‖) 2 μ
  weighted_energy_integrable : ∀ n, Integrable (fun r => w r * ‖c n r‖ ^ 2) μ
  pair_integrable : ∀ n, Integrable (fun r => (w r * (c n r * star (c (n + 2) r))).re) μ
  pair_envelope_integrable : ∀ n,
    Integrable (fun r => w r * ‖c n r‖ * ‖c (n + 2) r‖) μ

def radialMass {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (c : ℤ → α → ℂ) (n : ℤ) : ℝ :=
  ∫ r, ‖c n r‖ ^ 2 ∂μ

def radialBTerm {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (c : ℤ → α → ℂ) (w : α → ℝ) (n : ℤ) : ℝ :=
  (n : ℝ) ^ 2 * ∫ r, w r * ‖c n r‖ ^ 2 ∂μ

def radialMTerm {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (c : ℤ → α → ℂ) (w : α → ℝ) (n : ℤ) : ℝ :=
  ∫ r, (w r * ‖c n r‖) ^ 2 ∂μ

def radialGTerm {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (c : ℤ → α → ℂ) (n : ℤ) : ℝ :=
  (n : ℝ) ^ 2 * ((n : ℝ) ^ 2 - 1) * radialMass μ c n

def radialPairTerm {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (c : ℤ → α → ℂ) (w : α → ℝ) (n : ℤ) : ℝ :=
  ∫ r, (w r * (c n r * star (c (n + 2) r))).re ∂μ

def radialB {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (c : ℤ → α → ℂ) (w : α → ℝ) : ℝ :=
  4 * ∑' n : ℤ, radialBTerm μ c w n

def radialM {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (c : ℤ → α → ℂ) (w : α → ℝ) : ℝ :=
  4 * ∑' n : ℤ, radialMTerm μ c w n

def radialG {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (c : ℤ → α → ℂ) : ℝ :=
  4 * ∑' n : ℤ, radialGTerm μ c n

def radialDelta {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (c : ℤ → α → ℂ) (w : α → ℝ) : ℝ :=
  4 * ((radialPairTerm μ c w (-1)) +
    ∑' n : ℤ, if n = -1 then 0 else radialPairTerm μ c w n)

/-- Every nonexceptional edge has a unique endpoint of angular order at least two. -/
def highFrequency (n : ℤ) : ℤ :=
  if n ≤ -2 then n else if n = -1 then 0 else n + 2

/-- The lower endpoint in absolute angular order; the exceptional tie is assigned to `-1`. -/
def lowFrequency (n : ℤ) : ℤ :=
  if n ≤ -2 then n + 2 else n

/-- Each integrated mode pairing is bounded by the product of the radial L² sizes of its low and
high angular endpoints. This is the measure-theoretic step that the atomic sequence theorem alone
does not provide. -/
theorem radial_mode_pairing_abs_le {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {c : ℤ → α → ℂ} {w : α → ℝ}
    (h : RadialDomain μ c w) (n : ℤ) (hn : n ≠ -1) :
    |radialPairTerm μ c w n| ≤
      Real.sqrt (radialMTerm μ c w (lowFrequency n) *
        radialMass μ c (highFrequency n)) := by
  let f : α → ℝ := fun r => (w r * (c n r * star (c (n + 2) r))).re
  let env : α → ℝ := fun r => w r * ‖c n r‖ * ‖c (n + 2) r‖
  have hf : Integrable f μ := h.pair_integrable n
  have he : Integrable env μ := h.pair_envelope_integrable n
  have hpoint : ∀ᵐ r ∂μ, ‖f r‖ ≤ env r := by
    filter_upwards [h.weight_nonneg] with r hr
    have hp := scalar_mode_pairing (w r) (c n r) (c (n + 2) r) hr
    simpa [f, env] using hp
  have hfirst : ‖∫ r, f r ∂μ‖ ≤ ∫ r, ‖f r‖ ∂μ :=
    norm_integral_le_integral_norm f
  have hsecond : (∫ r, ‖f r‖ ∂μ) ≤ ∫ r, env r ∂μ :=
    integral_mono_ae hf.norm he hpoint
  have hfreq :
      (lowFrequency n = n ∧ highFrequency n = n + 2) ∨
        (lowFrequency n = n + 2 ∧ highFrequency n = n) := by
    by_cases hneg : n ≤ -2
    · right
      constructor <;> simp [lowFrequency, highFrequency, hneg]
    · left
      constructor
      · simp [lowFrequency, hneg]
      · simp [highFrequency, hneg, hn]
  have henvEq :
      (∫ r, env r ∂μ) =
        ∫ r, w r * ‖c (lowFrequency n) r‖ * ‖c (highFrequency n) r‖ ∂μ := by
    apply integral_congr_ae
    filter_upwards [] with r
    rcases hfreq with ⟨hl, hh⟩ | ⟨hl, hh⟩
    · change w r * ‖c n r‖ * ‖c (n + 2) r‖ = _
      rw [hl, hh]
    · change w r * ‖c n r‖ * ‖c (n + 2) r‖ = _
      rw [hl, hh]
      ring
  have hCauchy := integral_pairing_cauchy μ
    (fun r => w r * ‖c (lowFrequency n) r‖)
    (fun r => ‖c (highFrequency n) r‖)
    (h.weight_nonneg.mono fun r hr => mul_nonneg hr (norm_nonneg _))
    (Filter.Eventually.of_forall fun r => norm_nonneg _)
    (h.weighted_l2 (lowFrequency n)) (h.profile_l2 (highFrequency n))
  change |∫ r, f r ∂μ| ≤ _
  calc
    |∫ r, f r ∂μ| = ‖∫ r, f r ∂μ‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ r, ‖f r‖ ∂μ := hfirst
    _ ≤ ∫ r, env r ∂μ := hsecond
    _ = ∫ r, w r * ‖c (lowFrequency n) r‖ *
          ‖c (highFrequency n) r‖ ∂μ := henvEq
    _ ≤ Real.sqrt (radialMTerm μ c w (lowFrequency n) *
          radialMass μ c (highFrequency n)) := by
      simpa [radialMTerm, radialMass] using hCauchy

theorem radial_first_pair_abs_le {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {c : ℤ → α → ℂ} {w : α → ℝ}
    (h : RadialDomain μ c w) :
    |radialPairTerm μ c w (-1)| ≤
      Real.sqrt (radialMTerm μ c w (-1) * radialMass μ c 1) := by
  let f : α → ℝ := fun r => (w r * (c (-1) r * star (c 1 r))).re
  let env : α → ℝ := fun r => w r * ‖c (-1) r‖ * ‖c 1 r‖
  have hf : Integrable f μ := h.pair_integrable (-1)
  have he : Integrable env μ := h.pair_envelope_integrable (-1)
  have hpoint : ∀ᵐ r ∂μ, ‖f r‖ ≤ env r := by
    filter_upwards [h.weight_nonneg] with r hr
    have hp := scalar_mode_pairing (w r) (c (-1) r) (c 1 r) hr
    simpa [f, env] using hp
  have hCauchy := integral_pairing_cauchy μ
    (fun r => w r * ‖c (-1) r‖) (fun r => ‖c 1 r‖)
    (h.weight_nonneg.mono fun r hr => mul_nonneg hr (norm_nonneg _))
    (Filter.Eventually.of_forall fun r => norm_nonneg _)
    (h.weighted_l2 (-1)) (h.profile_l2 1)
  have hreal : |∫ r, f r ∂μ| ≤ ∫ r, ‖f r‖ ∂μ :=
    norm_integral_le_integral_norm f
  have hsecond : (∫ r, ‖f r‖ ∂μ) ≤ ∫ r, env r ∂μ :=
    integral_mono_ae hf.norm he hpoint
  calc
    |radialPairTerm μ c w (-1)| = |∫ r, f r ∂μ| := by
      rfl
    _ ≤ ∫ r, ‖f r‖ ∂μ := hreal
    _ ≤ ∫ r, env r ∂μ := hsecond
    _ = ∫ r, w r * ‖c (-1) r‖ * ‖c 1 r‖ ∂μ := rfl
    _ ≤ Real.sqrt (radialMTerm μ c w (-1) * radialMass μ c 1) := by
      simpa [radialMTerm, radialMass] using hCauchy

theorem highFrequency_injective : Function.Injective highFrequency := by
  intro a b hab
  rcases (show a ≤ -2 ∨ a = -1 ∨ 0 ≤ a by omega) with ha | ha | ha
  · rcases (show b ≤ -2 ∨ b = -1 ∨ 0 ≤ b by omega) with hb | hb | hb
    · simp [highFrequency, ha, hb] at hab
      exact hab
    · simp [highFrequency, ha, hb] at hab
      omega
    · simp [highFrequency, ha, (show ¬ b ≤ -2 by omega)] at hab
      omega
  · rcases (show b ≤ -2 ∨ b = -1 ∨ 0 ≤ b by omega) with hb | hb | hb
    · simp [highFrequency, ha, hb] at hab
      omega
    · simp [highFrequency, ha, hb] at hab
      exact ha.trans hb.symm
    · simp [highFrequency, ha, (show ¬ b ≤ -2 by omega)] at hab
      omega
  · rcases (show b ≤ -2 ∨ b = -1 ∨ 0 ≤ b by omega) with hb | hb | hb
    · simp [highFrequency, hb, (show ¬ a ≤ -2 by omega)] at hab
      omega
    · simp [highFrequency, hb, (show ¬ a ≤ -2 by omega)] at hab
      omega
    · simp [highFrequency, (show ¬ a ≤ -2 by omega), (show ¬ b ≤ -2 by omega)] at hab
      omega

/-- The polynomial angular weight is nonnegative at every integer frequency. -/
theorem angular_weight_nonneg (n : ℤ) :
    0 ≤ (n : ℝ) ^ 2 * ((n : ℝ) ^ 2 - 1) := by
  by_cases hn : n = 0
  · simp [hn]
  · have hn' : n ≤ -1 ∨ 1 ≤ n := by omega
    rcases hn' with hneg | hpos
    · have hsq : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
        have hcast : (n : ℝ) ≤ -1 := by exact_mod_cast hneg
        nlinarith [sq_nonneg ((n : ℝ) + 1)]
      positivity
    · have hcast : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hpos
      have hsq : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
      positivity

/-- On every nonfirst harmonic, the angular weight is at least twelve. -/
theorem angular_weight_ge_twelve {n : ℤ} (hn : n ≤ -2 ∨ 2 ≤ n) :
    12 ≤ (n : ℝ) ^ 2 * ((n : ℝ) ^ 2 - 1) := by
  have hsq : (4 : ℝ) ≤ (n : ℝ) ^ 2 := by
    rcases hn with hneg | hpos
    · have hcast : (n : ℝ) ≤ -2 := by exact_mod_cast hneg
      nlinarith [sq_nonneg ((n : ℝ) + 2)]
    · have hcast : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hpos
      nlinarith [sq_nonneg ((n : ℝ) - 2)]
  have hfac : 0 ≤ ((n : ℝ) ^ 2 - 4) * ((n : ℝ) ^ 2 + 3) :=
    mul_nonneg (by linarith) (by positivity)
  nlinarith [hfac]

variable {ι : Type*}

/-- Squared magnitude of a complex Fourier coefficient. -/
def coefficientEnergy (c : ℤ → ι → ℂ) (z : ℤ × ι) : ℝ :=
  ‖c z.1 z.2‖ ^ 2

/-- The spectral `B` summand, before its overall factor four. -/
def bSummand (c : ℤ → ι → ℂ) (w : ι → ℝ) (z : ℤ × ι) : ℝ :=
  (z.1 : ℝ) ^ 2 * w z.2 * coefficientEnergy c z

/-- The spectral `M` summand, before its overall factor four. -/
def mSummand (c : ℤ → ι → ℂ) (w : ι → ℝ) (z : ℤ × ι) : ℝ :=
  (w z.2) ^ 2 * coefficientEnergy c z

/-- The spectral `G` summand, before its overall factor four. -/
def gSummand (c : ℤ → ι → ℂ) (z : ℤ × ι) : ℝ :=
  (z.1 : ℝ) ^ 2 * ((z.1 : ℝ) ^ 2 - 1) * coefficientEnergy c z

/-- Sequence-sum versions of the three spectral quantities in equation (12). -/
def spectralB (c : ℤ → ι → ℂ) (w : ι → ℝ) : ℝ :=
  4 * ∑' z : ℤ × ι, bSummand c w z

def spectralM (c : ℤ → ι → ℂ) (w : ι → ℝ) : ℝ :=
  4 * ∑' z : ℤ × ι, mSummand c w z

def spectralG (c : ℤ → ι → ℂ) : ℝ :=
  4 * ∑' z : ℤ × ι, gSummand c z

/-- The real part of the Fourier multiplier pair `n` and `n+2`. -/
def pairingSummand (c : ℤ → ι → ℂ) (w : ι → ℝ) (z : ℤ × ι) : ℝ :=
  (w z.2 * (c z.1 z.2 * star (c (z.1 + 2) z.2))).re

/-- The signed spectral pairing, with its usual normalization. -/
def spectralDelta (c : ℤ → ι → ℂ) (w : ι → ℝ) : ℝ :=
  4 * ((∑' i : ι, pairingSummand c w (-1, i)) +
    ∑' z : ℤ × ι, if z.1 = -1 then 0 else pairingSummand c w z)

/-- Frequency-reindexed factors for edges other than the first-harmonic pair. -/
def edgeLowAmplitude (c : ℤ → ι → ℂ) (w : ι → ℝ) (z : ℤ × ι) : ℝ :=
  w z.2 * ‖c (lowFrequency z.1) z.2‖

def edgeHighAmplitude (c : ℤ → ι → ℂ) (z : ℤ × ι) : ℝ :=
  if z.1 = -1 then 0 else ‖c (highFrequency z.1) z.2‖

def edgeLowSquareTerm (c : ℤ → ι → ℂ) (w : ι → ℝ) (z : ℤ × ι) : ℝ :=
  (edgeLowAmplitude c w z) ^ 2

def edgeHighSquareTerm (c : ℤ → ι → ℂ) (z : ℤ × ι) : ℝ :=
  (edgeHighAmplitude c z) ^ 2

def spectralShiftEquiv : (ℤ × ι) ≃ (ℤ × ι) where
  toFun z := (z.1 + 2, z.2)
  invFun z := (z.1 - 2, z.2)
  left_inv := by intro z; ext <;> simp
  right_inv := by intro z; ext <;> simp

theorem coefficientEnergy_nonneg (c : ℤ → ι → ℂ) (z : ℤ × ι) :
    0 ≤ coefficientEnergy c z := sq_nonneg _

theorem bSummand_nonneg (c : ℤ → ι → ℂ) (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (z : ℤ × ι) : 0 ≤ bSummand c w z := by
  unfold bSummand coefficientEnergy
  exact mul_nonneg (mul_nonneg (sq_nonneg _) (hw _)) (sq_nonneg _)

theorem mSummand_nonneg (c : ℤ → ι → ℂ) (w : ι → ℝ)
    (_hw : ∀ i, 0 ≤ w i) (z : ℤ × ι) : 0 ≤ mSummand c w z := by
  unfold mSummand coefficientEnergy
  positivity

theorem gSummand_nonneg (c : ℤ → ι → ℂ) (z : ℤ × ι) : 0 ≤ gSummand c z := by
  unfold gSummand coefficientEnergy
  exact mul_nonneg (angular_weight_nonneg z.1) (sq_nonneg _)

theorem edgeHighMap_injective :
    Function.Injective (fun z : ℤ × ι => (highFrequency z.1, z.2)) := by
  intro x y h
  simp only [Prod.mk.injEq] at h
  rcases h with ⟨h₁, h₂⟩
  exact Prod.ext (highFrequency_injective h₁) h₂

theorem highFrequency_large_of_ne_first {n : ℤ} (hn : n ≠ -1) :
    highFrequency n ≤ -2 ∨ 2 ≤ highFrequency n := by
  by_cases hneg : n ≤ -2
  · left
    simp [highFrequency, hneg]
  · have hpos : 0 ≤ n := by omega
    right
    simp [highFrequency, hneg, hn, hpos]

theorem edgeLowSquare_le_endpoints (c : ℤ → ι → ℂ) (w : ι → ℝ)
    (_hw : ∀ i, 0 ≤ w i) (z : ℤ × ι) :
    edgeLowSquareTerm c w z ≤ mSummand c w z + mSummand c w (z.1 + 2, z.2) := by
  change (w z.2 * ‖c (lowFrequency z.1) z.2‖) ^ 2 ≤
    (w z.2) ^ 2 * ‖c z.1 z.2‖ ^ 2 +
      (w z.2) ^ 2 * ‖c (z.1 + 2) z.2‖ ^ 2
  have hn : 0 ≤ (w z.2) ^ 2 * ‖c z.1 z.2‖ ^ 2 :=
    mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hn2 : 0 ≤ (w z.2) ^ 2 * ‖c (z.1 + 2) z.2‖ ^ 2 :=
    mul_nonneg (sq_nonneg _) (sq_nonneg _)
  by_cases hneg : z.1 ≤ -2
  · rw [show lowFrequency z.1 = z.1 + 2 by simp [lowFrequency, hneg], mul_pow]
    exact le_add_of_nonneg_left hn
  · rw [show lowFrequency z.1 = z.1 by simp [lowFrequency, hneg], mul_pow]
    exact le_add_of_nonneg_right hn2

theorem edgeLowSquare_summable (c : ℤ → ι → ℂ) (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i)
    (hM : Summable (mSummand c w)) : Summable (edgeLowSquareTerm c w) := by
  have hshift : Summable (fun z : ℤ × ι => mSummand c w (z.1 + 2, z.2)) :=
    hM.comp_injective spectralShiftEquiv.injective
  have hsum := hM.add hshift
  exact hsum.of_nonneg_of_le
    (fun z => sq_nonneg (edgeLowAmplitude c w z))
    (edgeLowSquare_le_endpoints c w hw)

set_option maxHeartbeats 1000000 in
theorem edgeLowSquare_sum_le (c : ℤ → ι → ℂ) (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i)
    (hM : Summable (mSummand c w)) :
    ∑' z : ℤ × ι, edgeLowSquareTerm c w z ≤ 2 * ∑' z : ℤ × ι, mSummand c w z := by
  have hshift : Summable (fun z : ℤ × ι => mSummand c w (z.1 + 2, z.2)) :=
    hM.comp_injective spectralShiftEquiv.injective
  have hlow := edgeLowSquare_summable c w hw hM
  have hpoint := edgeLowSquare_le_endpoints c w hw
  have hshift_eq : (∑' z : ℤ × ι, mSummand c w (z.1 + 2, z.2)) =
      ∑' z : ℤ × ι, mSummand c w z := by
    exact spectralShiftEquiv.tsum_eq (mSummand c w)
  have hend : Summable (fun z : ℤ × ι =>
      mSummand c w z + mSummand c w (z.1 + 2, z.2)) := hM.add hshift
  have hsum_add : (∑' z : ℤ × ι,
      (mSummand c w z + mSummand c w (z.1 + 2, z.2))) =
      (∑' z : ℤ × ι, mSummand c w z) +
        ∑' z : ℤ × ι, mSummand c w (z.1 + 2, z.2) := by
    exact hM.tsum_add hshift
  have hle : (∑' z : ℤ × ι, edgeLowSquareTerm c w z) ≤
      ∑' z : ℤ × ι, (mSummand c w z + mSummand c w (z.1 + 2, z.2)) :=
    Summable.tsum_le_tsum hpoint hlow hend
  calc
    (∑' z : ℤ × ι, edgeLowSquareTerm c w z) ≤
        (∑' z : ℤ × ι, mSummand c w z) +
          ∑' z : ℤ × ι, mSummand c w (z.1 + 2, z.2) := by
      rw [← hsum_add]
      exact hle
    _ = 2 * ∑' z : ℤ × ι, mSummand c w z := by rw [hshift_eq]; ring

def edgeHighGSummand (c : ℤ → ι → ℂ) (z : ℤ × ι) : ℝ :=
  gSummand c (highFrequency z.1, z.2)

theorem edgeHighSquare_le_g (c : ℤ → ι → ℂ) (z : ℤ × ι) :
    edgeHighSquareTerm c z ≤ edgeHighGSummand c z / 12 := by
  by_cases hfirst : z.1 = -1
  · simp [edgeHighSquareTerm, edgeHighAmplitude, edgeHighGSummand, gSummand,
      coefficientEnergy, highFrequency, hfirst]
  · have hlarge := highFrequency_large_of_ne_first hfirst
    have hcoeff : 12 ≤ (highFrequency z.1 : ℝ) ^ 2 *
        ((highFrequency z.1 : ℝ) ^ 2 - 1) := angular_weight_ge_twelve hlarge
    have hnorm : 0 ≤ ‖c (highFrequency z.1) z.2‖ ^ 2 := sq_nonneg _
    have hmul := mul_le_mul_of_nonneg_right hcoeff hnorm
    simp [edgeHighSquareTerm, edgeHighAmplitude, edgeHighGSummand, gSummand,
      coefficientEnergy, hfirst]
    nlinarith

theorem edgeHighSquare_summable (c : ℤ → ι → ℂ)
    (hG : Summable (gSummand c)) : Summable (edgeHighSquareTerm c) := by
  have hcomp : Summable (edgeHighGSummand c) := hG.comp_injective edgeHighMap_injective
  exact (hcomp.div_const 12).of_nonneg_of_le
    (fun z => sq_nonneg (edgeHighAmplitude c z)) (edgeHighSquare_le_g c)

theorem edgeHighSquare_sum_le (c : ℤ → ι → ℂ)
    (hG : Summable (gSummand c)) :
    ∑' z : ℤ × ι, edgeHighSquareTerm c z ≤
      (∑' z : ℤ × ι, gSummand c z) / 12 := by
  have hcomp : Summable (edgeHighGSummand c) :=
    hG.comp_injective edgeHighMap_injective
  have hcompDiv : Summable (fun z : ℤ × ι => edgeHighGSummand c z / 12) :=
    hcomp.div_const 12
  have hhigh : Summable (edgeHighSquareTerm c) := hcompDiv.of_nonneg_of_le
    (fun z => sq_nonneg (edgeHighAmplitude c z))
    (edgeHighSquare_le_g c)
  have hle := hhigh.tsum_le_tsum (edgeHighSquare_le_g c) hcompDiv
  have hcompLe : (∑' z : ℤ × ι, edgeHighGSummand c z) ≤
      ∑' z : ℤ × ι, gSummand c z :=
    tsum_comp_le_tsum_of_inj hG (gSummand_nonneg c) edgeHighMap_injective
  calc
    ∑' z : ℤ × ι, edgeHighSquareTerm c z ≤
        (∑' z : ℤ × ι, edgeHighGSummand c z) / 12 := by
      calc
        ∑' z : ℤ × ι, edgeHighSquareTerm c z ≤
            ∑' z : ℤ × ι, edgeHighGSummand c z / 12 := hle
        _ = (∑' z : ℤ × ι, edgeHighGSummand c z) / 12 :=
          (hcomp.hasSum.div_const 12).tsum_eq
    _ ≤ (∑' z : ℤ × ι, gSummand c z) / 12 :=
      div_le_div_of_nonneg_right hcompLe (by norm_num)

def edgeCrossSummand (c : ℤ → ι → ℂ) (w : ι → ℝ) (z : ℤ × ι) : ℝ :=
  edgeLowAmplitude c w z * edgeHighAmplitude c z

set_option maxHeartbeats 1000000 in
theorem edgeCross_summable (c : ℤ → ι → ℂ) (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hM : Summable (mSummand c w))
    (hG : Summable (gSummand c)) : Summable (edgeCrossSummand c w) := by
  have hL := edgeLowSquare_summable c w hw hM
  have hH := edgeHighSquare_summable c hG
  apply (hL.add hH).of_nonneg_of_le
  · intro z
    exact mul_nonneg (mul_nonneg (hw z.2) (norm_nonneg _)) (by
      simp only [edgeHighAmplitude]
      split_ifs <;> positivity)
  · intro z
    have hs := sq_nonneg
      (edgeLowAmplitude c w z - edgeHighAmplitude c z)
    have hl := sq_nonneg (edgeLowAmplitude c w z)
    have hh := sq_nonneg (edgeHighAmplitude c z)
    unfold edgeCrossSummand edgeLowSquareTerm edgeHighSquareTerm
    nlinarith

def firstModeMap (p : Bool × ι) : ℤ × ι := (if p.1 then 1 else -1, p.2)

def firstModeSummand (c : ℤ → ι → ℂ) (w : ι → ℝ) (p : Bool × ι) : ℝ :=
  bSummand c w (firstModeMap p)

def firstPairSummand (c : ℤ → ι → ℂ) (w : ι → ℝ) (i : ι) : ℝ :=
  4 * w i * ‖c (-1) i‖ * ‖c 1 i‖

def nonfirstPairingSummand (c : ℤ → ι → ℂ) (w : ι → ℝ) (z : ℤ × ι) : ℝ :=
  if z.1 = -1 then 0 else pairingSummand c w z

theorem nonfirstPairing_abs_le_cross (c : ℤ → ι → ℂ) (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (z : ℤ × ι) :
    |nonfirstPairingSummand c w z| ≤ edgeCrossSummand c w z := by
  by_cases hfirst : z.1 = -1
  · simp [nonfirstPairingSummand, edgeCrossSummand, edgeHighAmplitude, hfirst]
  · have hscalar := scalar_mode_pairing (w z.2) (c z.1 z.2) (c (z.1 + 2) z.2) (hw z.2)
    have hfreq : edgeCrossSummand c w z =
        w z.2 * ‖c z.1 z.2‖ * ‖c (z.1 + 2) z.2‖ := by
      by_cases hneg : z.1 ≤ -2
      · simp [edgeCrossSummand, edgeLowAmplitude, edgeHighAmplitude,
          lowFrequency, highFrequency, hfirst, hneg]
        ring
      · simp [edgeCrossSummand, edgeLowAmplitude, edgeHighAmplitude,
          lowFrequency, highFrequency, hfirst, hneg]
    rw [show nonfirstPairingSummand c w z = pairingSummand c w z by
      simp [nonfirstPairingSummand, hfirst], hfreq]
    simpa [pairingSummand] using hscalar

theorem firstModeMap_injective {ι : Type*} :
    Function.Injective (firstModeMap (ι := ι)) := by
  intro x y h
  rcases x with ⟨xb, xi⟩
  rcases y with ⟨yb, yi⟩
  have h' := h
  simp only [firstModeMap, Prod.mk.injEq] at h'
  rcases h' with ⟨hf, hi⟩
  cases xb <;> cases yb <;> simp at hf <;> simp_all

theorem firstModeSummand_nonneg (c : ℤ → ι → ℂ) (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (p : Bool × ι) : 0 ≤ firstModeSummand c w p := by
  exact bSummand_nonneg c w hw (firstModeMap p)

theorem firstPairSummand_le_firstModes (c : ℤ → ι → ℂ) (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (i : ι) :
    firstPairSummand c w i ≤
      2 * (firstModeSummand c w (false, i) + firstModeSummand c w (true, i)) := by
  have h := first_harmonic_pairing (w i) (‖c (-1) i‖) (‖c 1 i‖) (hw i)
  have hL : firstPairSummand c w i =
      4 * w i * ‖c (-1) i‖ * ‖c 1 i‖ := rfl
  have hR : 2 * (firstModeSummand c w (false, i) + firstModeSummand c w (true, i)) =
      2 * w i * (‖c (-1) i‖ ^ 2 + ‖c 1 i‖ ^ 2) := by
    simp [firstModeSummand, firstModeMap, bSummand, coefficientEnergy]
    ring
  rw [hL, hR]
  exact h

theorem first_pair_summable (c : ℤ → ι → ℂ) (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hB : Summable (bSummand c w)) :
    Summable (firstPairSummand c w) := by
  have hFirst : Summable (firstModeSummand c w) :=
    hB.comp_injective (firstModeMap_injective (ι := ι))
  have hFalse : Summable (fun i => firstModeSummand c w (false, i)) := hFirst.prod_factor false
  have hTrue : Summable (fun i => firstModeSummand c w (true, i)) := hFirst.prod_factor true
  have hEnd : Summable (fun i =>
      2 * (firstModeSummand c w (false, i) + firstModeSummand c w (true, i))) :=
    ((hFalse.add hTrue).mul_left 2)
  exact hEnd.of_nonneg_of_le
    (fun i => by
      unfold firstPairSummand
      exact mul_nonneg
        (mul_nonneg (mul_nonneg (by norm_num) (hw i)) (norm_nonneg _))
        (norm_nonneg _))
    (firstPairSummand_le_firstModes c w hw)

set_option maxHeartbeats 1000000 in
theorem first_pair_mass_le_B (c : ℤ → ι → ℂ) (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hB : Summable (bSummand c w)) :
    ∑' i, firstPairSummand c w i ≤ spectralB c w / 2 := by
  have hFirst : Summable (firstModeSummand c w) :=
    hB.comp_injective (firstModeMap_injective (ι := ι))
  have hFirstBound : (∑' p : Bool × ι, firstModeSummand c w p) ≤
      ∑' z : ℤ × ι, bSummand c w z :=
    tsum_comp_le_tsum_of_inj hB (bSummand_nonneg c w hw) (firstModeMap_injective (ι := ι))
  have hFalse : Summable (fun i => firstModeSummand c w (false, i)) := hFirst.prod_factor false
  have hTrue : Summable (fun i => firstModeSummand c w (true, i)) := hFirst.prod_factor true
  have hEnd : Summable (fun i =>
      2 * (firstModeSummand c w (false, i) + firstModeSummand c w (true, i))) :=
    ((hFalse.add hTrue).mul_left 2)
  have hPair : Summable (firstPairSummand c w) := hEnd.of_nonneg_of_le
    (fun i => by
      unfold firstPairSummand
      exact mul_nonneg
        (mul_nonneg (mul_nonneg (by norm_num) (hw i)) (norm_nonneg _))
        (norm_nonneg _))
    (firstPairSummand_le_firstModes c w hw)
  have hSplit : (∑' p : Bool × ι, firstModeSummand c w p) =
      (∑' i, firstModeSummand c w (false, i)) +
        ∑' i, firstModeSummand c w (true, i) := by
    rw [hFirst.tsum_prod]
    simp [tsum_fintype, add_comm]
  have hEndSum : (∑' i, 2 *
      (firstModeSummand c w (false, i) + firstModeSummand c w (true, i))) =
      2 * (∑' i, firstModeSummand c w (false, i) +
        ∑' i, firstModeSummand c w (true, i)) := by
    calc
      _ = 2 * ∑' i, (firstModeSummand c w (false, i) +
          firstModeSummand c w (true, i)) :=
        (hFalse.add hTrue).tsum_mul_left 2
      _ = _ := by rw [hFalse.tsum_add hTrue]
  calc
    ∑' i, firstPairSummand c w i ≤
        ∑' i, 2 * (firstModeSummand c w (false, i) +
          firstModeSummand c w (true, i)) :=
      hPair.tsum_le_tsum (firstPairSummand_le_firstModes c w hw) hEnd
    _ = 2 * (∑' p : Bool × ι, firstModeSummand c w p) := by
      rw [hEndSum, ← hSplit]
    _ ≤ 2 * ∑' z : ℤ × ι, bSummand c w z :=
      mul_le_mul_of_nonneg_left hFirstBound (by norm_num)
    _ = spectralB c w / 2 := by simp [spectralB]; ring

theorem specialPairing_abs_mul_four_le (c : ℤ → ι → ℂ) (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (i : ι) :
    4 * |pairingSummand c w (-1, i)| ≤ firstPairSummand c w i := by
  have h := scalar_mode_pairing (w i) (c (-1) i) (c 1 i) (hw i)
  change 4 * |(w i * (c (-1) i * star (c 1 i))).re| ≤
    4 * w i * ‖c (-1) i‖ * ‖c 1 i‖
  nlinarith

theorem edgeCross_sum_le_cauchy (c : ℤ → ι → ℂ) (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hM : Summable (mSummand c w))
    (hG : Summable (gSummand c)) :
    ∑' z : ℤ × ι, edgeCrossSummand c w z ≤
      Real.sqrt ((∑' z : ℤ × ι, edgeLowSquareTerm c w z) *
        (∑' z : ℤ × ι, edgeHighSquareTerm c z)) := by
  have hLA : ∀ z, 0 ≤ edgeLowAmplitude c w z := by
    intro z
    exact mul_nonneg (hw z.2) (norm_nonneg _)
  have hHA : ∀ z, 0 ≤ edgeHighAmplitude c z := by
    intro z
    simp only [edgeHighAmplitude]
    split_ifs <;> positivity
  simpa [edgeCrossSummand, edgeLowSquareTerm, edgeHighSquareTerm] using
    annular_pairing_cauchy (edgeLowAmplitude c w) (edgeHighAmplitude c)
      hLA hHA (edgeLowSquare_summable c w hw hM) (edgeHighSquare_summable c hG)

theorem nonfirst_pairing_bound (c : ℤ → ι → ℂ) (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hM : Summable (mSummand c w))
    (hG : Summable (gSummand c)) :
    4 * (∑' z : ℤ × ι, edgeCrossSummand c w z) ≤
      Real.sqrt (spectralM c w * spectralG c / 6) := by
  let L : ℝ := ∑' z : ℤ × ι, edgeLowSquareTerm c w z
  let H : ℝ := ∑' z : ℤ × ι, edgeHighSquareTerm c z
  let MS : ℝ := ∑' z : ℤ × ι, mSummand c w z
  let GS : ℝ := ∑' z : ℤ × ι, gSummand c z
  have hL : 0 ≤ L := tsum_nonneg fun z => sq_nonneg (edgeLowAmplitude c w z)
  have hH : 0 ≤ H := tsum_nonneg fun z => sq_nonneg (edgeHighAmplitude c z)
  have hM0 : 0 ≤ MS := tsum_nonneg fun z => mSummand_nonneg c w hw z
  have hG0 : 0 ≤ GS := tsum_nonneg fun z => gSummand_nonneg c z
  have hSM : 0 ≤ spectralM c w := by
    dsimp [spectralM, MS]
    nlinarith [hM0]
  have hSG : 0 ≤ spectralG c := by
    dsimp [spectralG, GS]
    nlinarith [hG0]
  have hLB : L ≤ spectralM c w / 2 := by
    dsimp [L, MS, spectralM]
    have h := edgeLowSquare_sum_le c w hw hM
    nlinarith
  have hHB : H ≤ spectralG c / 48 := by
    dsimp [H, GS, spectralG]
    have h := edgeHighSquare_sum_le c hG
    linarith
  have hprod : L * H ≤ spectralM c w * spectralG c / 96 := by
    calc
      L * H ≤ (spectralM c w / 2) * (spectralG c / 48) := by
        gcongr
      _ = spectralM c w * spectralG c / 96 := by ring
  have hroot : 4 * Real.sqrt (L * H) ≤ Real.sqrt (spectralM c w * spectralG c / 6) := by
    have hscaled : 16 * (L * H) ≤ spectralM c w * spectralG c / 6 := by
      nlinarith [hprod]
    have hmul : Real.sqrt (16 * (L * H)) = 4 * Real.sqrt (L * H) := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 16) (L * H)]
      rw [show (16 : ℝ) = (4 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [← hmul]
    exact Real.sqrt_le_sqrt hscaled
  have hcross := edgeCross_sum_le_cauchy c w hw hM hG
  dsimp [L, H] at hroot
  linarith [hcross]


theorem nonfirstPairing_summable (c : ℤ → ι → ℂ) (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hM : Summable (mSummand c w))
    (hG : Summable (gSummand c)) : Summable (nonfirstPairingSummand c w) := by
  have hCross := edgeCross_summable c w hw hM hG
  have hAbs : Summable (fun z => |nonfirstPairingSummand c w z|) :=
    hCross.of_nonneg_of_le (fun z => abs_nonneg _)
      (nonfirstPairing_abs_le_cross c w hw)
  apply Summable.of_norm
  simpa only [Real.norm_eq_abs] using hAbs

set_option maxHeartbeats 1000000 in
theorem nonfirst_delta_abs_le (c : ℤ → ι → ℂ) (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hM : Summable (mSummand c w))
    (hG : Summable (gSummand c)) :
    |4 * ∑' z : ℤ × ι, nonfirstPairingSummand c w z| ≤
      Real.sqrt (spectralM c w * spectralG c / 6) := by
  have hNon := nonfirstPairing_summable c w hw hM hG
  have hCross := edgeCross_summable c w hw hM hG
  have hAbsSummable : Summable (fun z => |nonfirstPairingSummand c w z|) :=
    hCross.of_nonneg_of_le (fun z => abs_nonneg _) (nonfirstPairing_abs_le_cross c w hw)
  have hAbsNorm : Summable (fun z => ‖nonfirstPairingSummand c w z‖) := by
    simpa only [Real.norm_eq_abs] using hAbsSummable
  have hAbs : |∑' z : ℤ × ι, nonfirstPairingSummand c w z| ≤
      ∑' z : ℤ × ι, |nonfirstPairingSummand c w z| := by
    simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hAbsNorm
  have hMono : (∑' z : ℤ × ι, |nonfirstPairingSummand c w z|) ≤
      ∑' z : ℤ × ι, edgeCrossSummand c w z :=
    hAbsSummable.tsum_le_tsum (nonfirstPairing_abs_le_cross c w hw) hCross
  calc
    |4 * ∑' z : ℤ × ι, nonfirstPairingSummand c w z| =
        4 * |∑' z : ℤ × ι, nonfirstPairingSummand c w z| := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    _ ≤ 4 * ∑' z : ℤ × ι, |nonfirstPairingSummand c w z| :=
      mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using hAbs) (by norm_num)
    _ ≤ 4 * ∑' z : ℤ × ι, edgeCrossSummand c w z :=
      mul_le_mul_of_nonneg_left hMono (by norm_num)
    _ ≤ Real.sqrt (spectralM c w * spectralG c / 6) :=
      nonfirst_pairing_bound c w hw hM hG

set_option maxHeartbeats 1000000 in
theorem first_delta_abs_le_B (c : ℤ → ι → ℂ) (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hB : Summable (bSummand c w)) :
    |4 * ∑' i, pairingSummand c w (-1, i)| ≤ spectralB c w / 2 := by
  have hFirst := first_pair_summable c w hw hB
  have hSpecialAbs : Summable (fun i => |pairingSummand c w (-1, i)|) :=
    hFirst.of_nonneg_of_le (fun i => abs_nonneg _) (fun i => by
      have hi := specialPairing_abs_mul_four_le c w hw i
      have hp : 0 ≤ firstPairSummand c w i := by
        unfold firstPairSummand
        exact mul_nonneg
          (mul_nonneg (mul_nonneg (by norm_num) (hw i)) (norm_nonneg _))
          (norm_nonneg _)
      nlinarith [hi, hp])
  have hPairMass := first_pair_mass_le_B c w hw hB
  have hNorm : |∑' i, pairingSummand c w (-1, i)| ≤
      ∑' i, |pairingSummand c w (-1, i)| := by
    have hSpecialNorm : Summable (fun i => ‖pairingSummand c w (-1, i)‖) := by
      simpa only [Real.norm_eq_abs] using hSpecialAbs
    simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hSpecialNorm
  have hScaled : Summable (fun i => 4 * |pairingSummand c w (-1, i)|) :=
    hSpecialAbs.mul_left 4
  have hScaledLe : (∑' i, 4 * |pairingSummand c w (-1, i)|) ≤
      ∑' i, firstPairSummand c w i :=
    hScaled.tsum_le_tsum (specialPairing_abs_mul_four_le c w hw) hFirst
  calc
    |4 * ∑' i, pairingSummand c w (-1, i)| =
        4 * |∑' i, pairingSummand c w (-1, i)| := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    _ ≤ 4 * ∑' i, |pairingSummand c w (-1, i)| :=
      mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using hNorm) (by norm_num)
    _ = ∑' i, 4 * |pairingSummand c w (-1, i)| :=
      (hSpecialAbs.tsum_mul_left 4).symm
    _ ≤ ∑' i, firstPairSummand c w i := hScaledLe
    _ ≤ spectralB c w / 2 := hPairMass

/-- The angular weight makes `G` nonnegative mode by mode, hence also after summation. -/
theorem spectralG_nonneg (c : ℤ → ι → ℂ) : 0 ≤ spectralG c := by
  unfold spectralG
  exact mul_nonneg (by norm_num) (tsum_nonneg (gSummand_nonneg c))

set_option maxHeartbeats 1000000 in
/-- The complete integer-mode estimate. The exceptional edge from `-1` to `1` is paired
separately; every remaining adjacent pair is charged to the annular modes `|n| ≥ 2`. -/
theorem spectralDelta_bound (c : ℤ → ι → ℂ) (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hB : Summable (bSummand c w))
    (hM : Summable (mSummand c w)) (hG : Summable (gSummand c)) :
    0 ≤ spectralG c ∧
      |spectralDelta c w| ≤ spectralB c w / 2 +
        Real.sqrt (spectralM c w * spectralG c / 6) := by
  have hFirst := first_delta_abs_le_B c w hw hB
  have hRest := nonfirst_delta_abs_le c w hw hM hG
  constructor
  · exact spectralG_nonneg c
  · change |4 * ((∑' i : ι, pairingSummand c w (-1, i)) +
      ∑' z : ℤ × ι, if z.1 = -1 then 0 else pairingSummand c w z)| ≤ _
    calc
      |4 * ((∑' i : ι, pairingSummand c w (-1, i)) +
          ∑' z : ℤ × ι, if z.1 = -1 then 0 else pairingSummand c w z)| =
          |4 * ∑' i : ι, pairingSummand c w (-1, i) +
            4 * ∑' z : ℤ × ι, nonfirstPairingSummand c w z| := by
              congr 1
              unfold nonfirstPairingSummand
              ring
      _ ≤ |4 * ∑' i : ι, pairingSummand c w (-1, i)| +
            |4 * ∑' z : ℤ × ι, nonfirstPairingSummand c w z| := abs_add_le _ _
      _ ≤ spectralB c w / 2 + Real.sqrt (spectralM c w * spectralG c / 6) :=
        add_le_add hFirst hRest

/-- Radial square masses carried by the low and high endpoints of an integer edge. -/
def radialLowSquare {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (c : ℤ → α → ℂ) (w : α → ℝ) (n : ℤ) : ℝ :=
  radialMTerm μ c w (lowFrequency n)

def radialHighSquare {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (c : ℤ → α → ℂ) (n : ℤ) : ℝ :=
  if n = -1 then 0 else radialMass μ c (highFrequency n)

def radialLowAmplitude {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (c : ℤ → α → ℂ) (w : α → ℝ) (n : ℤ) : ℝ :=
  Real.sqrt (radialLowSquare μ c w n)

def radialHighAmplitude {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (c : ℤ → α → ℂ) (n : ℤ) : ℝ :=
  Real.sqrt (radialHighSquare μ c n)

def radialCrossTerm {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (c : ℤ → α → ℂ) (w : α → ℝ) (n : ℤ) : ℝ :=
  radialLowAmplitude μ c w n * radialHighAmplitude μ c n

theorem radialMass_nonneg {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (c : ℤ → α → ℂ) (n : ℤ) : 0 ≤ radialMass μ c n := by
  exact integral_nonneg fun r => sq_nonneg ‖c n r‖

theorem radialMTerm_nonneg {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (c : ℤ → α → ℂ) (w : α → ℝ) (n : ℤ) : 0 ≤ radialMTerm μ c w n := by
  exact integral_nonneg fun r => sq_nonneg (w r * ‖c n r‖)

theorem radialBTerm_nonneg {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {c : ℤ → α → ℂ} {w : α → ℝ} (h : RadialDomain μ c w) (n : ℤ) :
    0 ≤ radialBTerm μ c w n := by
  unfold radialBTerm
  apply mul_nonneg (sq_nonneg _)
  apply integral_nonneg_of_ae
  filter_upwards [h.weight_nonneg] with r hr
  exact mul_nonneg hr (sq_nonneg _)

theorem radialGTerm_nonneg {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (c : ℤ → α → ℂ) (n : ℤ) : 0 ≤ radialGTerm μ c n := by
  unfold radialGTerm
  exact mul_nonneg (angular_weight_nonneg n) (radialMass_nonneg μ c n)

theorem radialLowSquare_le_endpoints {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (c : ℤ → α → ℂ) (w : α → ℝ) (n : ℤ) :
    radialLowSquare μ c w n ≤ radialMTerm μ c w n + radialMTerm μ c w (n + 2) := by
  by_cases hneg : n ≤ -2
  · rw [radialLowSquare, show lowFrequency n = n + 2 by simp [lowFrequency, hneg]]
    exact le_add_of_nonneg_left (radialMTerm_nonneg μ c w n)
  · rw [radialLowSquare, show lowFrequency n = n by simp [lowFrequency, hneg]]
    exact le_add_of_nonneg_right (radialMTerm_nonneg μ c w (n + 2))

theorem radialHighSquare_le_g {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (c : ℤ → α → ℂ) (n : ℤ) :
    radialHighSquare μ c n ≤ radialGTerm μ c (highFrequency n) / 12 := by
  by_cases hfirst : n = -1
  · simp [radialHighSquare, radialGTerm, radialMass, highFrequency, hfirst]
  · have hlarge := highFrequency_large_of_ne_first hfirst
    have hweight : 12 ≤ (highFrequency n : ℝ) ^ 2 *
        ((highFrequency n : ℝ) ^ 2 - 1) := angular_weight_ge_twelve hlarge
    have hmass := radialMass_nonneg μ c (highFrequency n)
    unfold radialHighSquare
    simp only [hfirst, ↓reduceIte]
    unfold radialGTerm
    nlinarith [mul_le_mul_of_nonneg_right hweight hmass]

def radialShiftEquiv : ℤ ≃ ℤ where
  toFun n := n + 2
  invFun n := n - 2
  left_inv := by intro n; change n + 2 - 2 = n; omega
  right_inv := by intro n; change n - 2 + 2 = n; omega

theorem radialLowSquare_summable {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (c : ℤ → α → ℂ) (w : α → ℝ)
    (hM : Summable (radialMTerm μ c w)) : Summable (radialLowSquare μ c w) := by
  have hshift : Summable (fun n : ℤ => radialMTerm μ c w (n + 2)) :=
    hM.comp_injective radialShiftEquiv.injective
  exact (hM.add hshift).of_nonneg_of_le
    (fun n => radialMTerm_nonneg μ c w (lowFrequency n))
    (radialLowSquare_le_endpoints μ c w)

theorem radialLowSquare_sum_le {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (c : ℤ → α → ℂ) (w : α → ℝ)
    (hM : Summable (radialMTerm μ c w)) :
    ∑' n : ℤ, radialLowSquare μ c w n ≤ 2 * ∑' n : ℤ, radialMTerm μ c w n := by
  have hshift : Summable (fun n : ℤ => radialMTerm μ c w (n + 2)) :=
    hM.comp_injective radialShiftEquiv.injective
  have hlow := radialLowSquare_summable μ c w hM
  have hpoint := radialLowSquare_le_endpoints μ c w
  have hshiftEq : (∑' n : ℤ, radialMTerm μ c w (n + 2)) =
      ∑' n : ℤ, radialMTerm μ c w n := radialShiftEquiv.tsum_eq _
  have hend : Summable (fun n : ℤ =>
      radialMTerm μ c w n + radialMTerm μ c w (n + 2)) := hM.add hshift
  have hsumAdd : (∑' n : ℤ,
      (radialMTerm μ c w n + radialMTerm μ c w (n + 2))) =
      (∑' n : ℤ, radialMTerm μ c w n) +
        ∑' n : ℤ, radialMTerm μ c w (n + 2) := hM.tsum_add hshift
  have hle : (∑' n : ℤ, radialLowSquare μ c w n) ≤
      ∑' n : ℤ, (radialMTerm μ c w n + radialMTerm μ c w (n + 2)) :=
    hlow.tsum_le_tsum hpoint hend
  calc
    ∑' n : ℤ, radialLowSquare μ c w n ≤
        (∑' n : ℤ, radialMTerm μ c w n) +
          ∑' n : ℤ, radialMTerm μ c w (n + 2) := by rw [← hsumAdd]; exact hle
    _ = 2 * ∑' n : ℤ, radialMTerm μ c w n := by rw [hshiftEq]; ring

theorem radialHighSquare_summable {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (c : ℤ → α → ℂ)
    (hG : Summable (radialGTerm μ c)) : Summable (radialHighSquare μ c) := by
  have hcomp : Summable (fun n : ℤ => radialGTerm μ c (highFrequency n)) :=
    hG.comp_injective highFrequency_injective
  exact (hcomp.div_const 12).of_nonneg_of_le
    (fun n => by
      by_cases hn : n = -1
      · simp [radialHighSquare, hn]
      · simp [radialHighSquare, hn]
        exact radialMass_nonneg μ c (highFrequency n))
    (radialHighSquare_le_g μ c)

theorem radialHighSquare_sum_le {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (c : ℤ → α → ℂ)
    (hG : Summable (radialGTerm μ c)) :
    ∑' n : ℤ, radialHighSquare μ c n ≤
      (∑' n : ℤ, radialGTerm μ c n) / 12 := by
  have hcomp : Summable (fun n : ℤ => radialGTerm μ c (highFrequency n)) :=
    hG.comp_injective highFrequency_injective
  have hdiv : Summable (fun n : ℤ => radialGTerm μ c (highFrequency n) / 12) :=
    hcomp.div_const 12
  have hhigh : Summable (radialHighSquare μ c) :=
    hdiv.of_nonneg_of_le (fun n => by
      by_cases hn : n = -1
      · simp [radialHighSquare, hn]
      · simp [radialHighSquare, hn]
        exact radialMass_nonneg μ c (highFrequency n))
      (radialHighSquare_le_g μ c)
  have hle : (∑' n : ℤ, radialHighSquare μ c n) ≤
      (∑' n : ℤ, radialGTerm μ c (highFrequency n)) / 12 := by
    calc
      ∑' n : ℤ, radialHighSquare μ c n ≤
          ∑' n : ℤ, radialGTerm μ c (highFrequency n) / 12 :=
        hhigh.tsum_le_tsum (radialHighSquare_le_g μ c) hdiv
      _ = (∑' n : ℤ, radialGTerm μ c (highFrequency n)) / 12 :=
        (hcomp.hasSum.div_const 12).tsum_eq
  have hcompLe : (∑' n : ℤ, radialGTerm μ c (highFrequency n)) ≤
      ∑' n : ℤ, radialGTerm μ c n :=
    tsum_comp_le_tsum_of_inj hG (radialGTerm_nonneg μ c) highFrequency_injective
  exact le_trans hle (div_le_div_of_nonneg_right hcompLe (by norm_num))

theorem radialLowAmplitude_nonneg {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (c : ℤ → α → ℂ) (w : α → ℝ) (n : ℤ) :
    0 ≤ radialLowAmplitude μ c w n := Real.sqrt_nonneg _

theorem radialHighAmplitude_nonneg {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (c : ℤ → α → ℂ) (n : ℤ) :
    0 ≤ radialHighAmplitude μ c n := Real.sqrt_nonneg _

theorem radialLowAmplitude_sq {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (c : ℤ → α → ℂ) (w : α → ℝ) (n : ℤ) :
    radialLowAmplitude μ c w n ^ 2 = radialLowSquare μ c w n := by
  exact Real.sq_sqrt (radialMTerm_nonneg μ c w (lowFrequency n))

theorem radialHighAmplitude_sq {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (c : ℤ → α → ℂ) (n : ℤ) :
    radialHighAmplitude μ c n ^ 2 = radialHighSquare μ c n := by
  unfold radialHighAmplitude
  exact Real.sq_sqrt (by
    by_cases hn : n = -1
    · simp [radialHighSquare, hn]
    · simp [radialHighSquare, hn, radialMass_nonneg])

theorem radialCross_summable {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (c : ℤ → α → ℂ) (w : α → ℝ)
    (hM : Summable (radialMTerm μ c w)) (hG : Summable (radialGTerm μ c)) :
    Summable (radialCrossTerm μ c w) := by
  have hL := radialLowSquare_summable μ c w hM
  have hH := radialHighSquare_summable μ c hG
  have hLA : Summable (fun n => radialLowAmplitude μ c w n ^ 2) :=
    hL.congr (fun n => (radialLowAmplitude_sq μ c w n).symm)
  have hHA : Summable (fun n => radialHighAmplitude μ c n ^ 2) :=
    hH.congr (fun n => (radialHighAmplitude_sq μ c n).symm)
  have hSquares := hLA.add hHA
  apply hSquares.of_nonneg_of_le
  · intro n
    exact mul_nonneg (radialLowAmplitude_nonneg μ c w n)
      (radialHighAmplitude_nonneg μ c n)
  · intro n
    have hsq := sq_nonneg
      (radialLowAmplitude μ c w n - radialHighAmplitude μ c n)
    have hl := sq_nonneg (radialLowAmplitude μ c w n)
    have hh := sq_nonneg (radialHighAmplitude μ c n)
    unfold radialCrossTerm
    nlinarith

theorem radialCross_sum_le_cauchy {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (c : ℤ → α → ℂ) (w : α → ℝ)
    (hM : Summable (radialMTerm μ c w)) (hG : Summable (radialGTerm μ c)) :
    ∑' n : ℤ, radialCrossTerm μ c w n ≤
      Real.sqrt ((∑' n : ℤ, radialLowSquare μ c w n) *
        (∑' n : ℤ, radialHighSquare μ c n)) := by
  have hL := radialLowSquare_summable μ c w hM
  have hH := radialHighSquare_summable μ c hG
  have hLA : Summable (fun n => radialLowAmplitude μ c w n ^ 2) :=
    hL.congr (fun n => (radialLowAmplitude_sq μ c w n).symm)
  have hHA : Summable (fun n => radialHighAmplitude μ c n ^ 2) :=
    hH.congr (fun n => (radialHighAmplitude_sq μ c n).symm)
  have h := annular_pairing_cauchy (radialLowAmplitude μ c w)
    (radialHighAmplitude μ c) (fun n => radialLowAmplitude_nonneg μ c w n)
    (fun n => radialHighAmplitude_nonneg μ c n) hLA hHA
  simpa [radialCrossTerm, ← radialLowAmplitude_sq μ c w,
    ← radialHighAmplitude_sq μ c] using h

theorem radial_nonfirst_abs_le_cross {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {c : ℤ → α → ℂ} {w : α → ℝ}
    (h : RadialDomain μ c w) (n : ℤ) :
    |(if n = -1 then 0 else radialPairTerm μ c w n)| ≤
      radialCrossTerm μ c w n := by
  by_cases hfirst : n = -1
  · simp [radialCrossTerm, radialHighAmplitude, radialHighSquare, hfirst]
  · have hp := radial_mode_pairing_abs_le h n hfirst
    have hlow := radialMTerm_nonneg μ c w (lowFrequency n)
    have hhi := radialMass_nonneg μ c (highFrequency n)
    calc
      |(if n = -1 then 0 else radialPairTerm μ c w n)| =
          |radialPairTerm μ c w n| := by simp [hfirst]
      _ ≤ Real.sqrt (radialMTerm μ c w (lowFrequency n) *
            radialMass μ c (highFrequency n)) := hp
      _ = Real.sqrt (radialMTerm μ c w (lowFrequency n)) *
            Real.sqrt (radialMass μ c (highFrequency n)) := Real.sqrt_mul hlow _
      _ = radialCrossTerm μ c w n := by
        simp only [radialCrossTerm, radialLowAmplitude, radialLowSquare,
          radialHighAmplitude, radialHighSquare, ite_eq_right hfirst]

set_option maxHeartbeats 1000000 in
theorem radial_nonfirst_pairing_bound {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {c : ℤ → α → ℂ} {w : α → ℝ}
    (h : RadialDomain μ c w)
    (hM : Summable (radialMTerm μ c w)) (hG : Summable (radialGTerm μ c)) :
    |4 * (∑' n : ℤ, if n = -1 then 0 else radialPairTerm μ c w n)| ≤
      Real.sqrt (radialM μ c w * radialG μ c / 6) := by
  have hCross := radialCross_summable μ c w hM hG
  have hAbsSummable : Summable (fun n : ℤ =>
      |if n = -1 then 0 else radialPairTerm μ c w n|) :=
    hCross.of_nonneg_of_le (fun n => abs_nonneg _) (radial_nonfirst_abs_le_cross h)
  have hAbsNorm : Summable (fun n : ℤ =>
      ‖if n = -1 then 0 else radialPairTerm μ c w n‖) := by
    simpa only [Real.norm_eq_abs] using hAbsSummable
  have hTriangle :
      |∑' n : ℤ, if n = -1 then 0 else radialPairTerm μ c w n| ≤
        ∑' n : ℤ, |if n = -1 then 0 else radialPairTerm μ c w n| := by
    simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hAbsNorm
  have hMono :
      (∑' n : ℤ, |if n = -1 then 0 else radialPairTerm μ c w n|) ≤
        ∑' n : ℤ, radialCrossTerm μ c w n :=
    hAbsSummable.tsum_le_tsum (radial_nonfirst_abs_le_cross h) hCross
  let L : ℝ := ∑' n : ℤ, radialLowSquare μ c w n
  let H : ℝ := ∑' n : ℤ, radialHighSquare μ c n
  let MS : ℝ := ∑' n : ℤ, radialMTerm μ c w n
  let GS : ℝ := ∑' n : ℤ, radialGTerm μ c n
  have hL : 0 ≤ L := tsum_nonneg fun n => radialMTerm_nonneg μ c w (lowFrequency n)
  have hH : 0 ≤ H := tsum_nonneg fun n => by
    by_cases hn : n = -1
    · simp [radialHighSquare, hn]
    · simp [radialHighSquare, hn, radialMass_nonneg]
  have hM0 : 0 ≤ MS := tsum_nonneg fun n => radialMTerm_nonneg μ c w n
  have hG0 : 0 ≤ GS := tsum_nonneg fun n => radialGTerm_nonneg μ c n
  have hSM : 0 ≤ radialM μ c w := by dsimp [radialM, MS]; nlinarith [hM0]
  have hSG : 0 ≤ radialG μ c := by dsimp [radialG, GS]; nlinarith [hG0]
  have hLB : L ≤ radialM μ c w / 2 := by
    dsimp [L, MS, radialM]
    have h := radialLowSquare_sum_le μ c w hM
    nlinarith
  have hHB : H ≤ radialG μ c / 48 := by
    dsimp [H, GS, radialG]
    have h := radialHighSquare_sum_le μ c hG
    linarith
  have hprod : L * H ≤ radialM μ c w * radialG μ c / 96 := by
    calc
      L * H ≤ (radialM μ c w / 2) * (radialG μ c / 48) := by gcongr
      _ = radialM μ c w * radialG μ c / 96 := by ring
  have hroot : 4 * Real.sqrt (L * H) ≤
      Real.sqrt (radialM μ c w * radialG μ c / 6) := by
    have hscaled : 16 * (L * H) ≤ radialM μ c w * radialG μ c / 6 := by nlinarith [hprod]
    have hmul : Real.sqrt (16 * (L * H)) = 4 * Real.sqrt (L * H) := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 16) (L * H)]
      rw [show (16 : ℝ) = (4 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [← hmul]
    exact Real.sqrt_le_sqrt hscaled
  have hcrossBound := radialCross_sum_le_cauchy μ c w hM hG
  dsimp [L, H] at hroot
  calc
    |4 * (∑' n : ℤ, if n = -1 then 0 else radialPairTerm μ c w n)| =
        4 * |∑' n : ℤ, if n = -1 then 0 else radialPairTerm μ c w n| := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    _ ≤ 4 * (∑' n : ℤ, |if n = -1 then 0 else radialPairTerm μ c w n|) :=
      mul_le_mul_of_nonneg_left hTriangle (by norm_num)
    _ ≤ 4 * (∑' n : ℤ, radialCrossTerm μ c w n) :=
      mul_le_mul_of_nonneg_left hMono (by norm_num)
    _ ≤ Real.sqrt (radialM μ c w * radialG μ c / 6) := by linarith [hcrossBound, hroot]

theorem radial_first_pairing_bound {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {c : ℤ → α → ℂ} {w : α → ℝ}
    (h : RadialDomain μ c w) (hB : Summable (radialBTerm μ c w)) :
    |4 * radialPairTerm μ c w (-1)| ≤ radialB μ c w / 2 := by
  let f : α → ℝ := fun r => (w r * (c (-1) r * star (c 1 r))).re
  let env : α → ℝ := fun r => w r * ‖c (-1) r‖ * ‖c 1 r‖
  let bminus : α → ℝ := fun r => w r * ‖c (-1) r‖ ^ 2
  let bplus : α → ℝ := fun r => w r * ‖c 1 r‖ ^ 2
  have hf : Integrable f μ := h.pair_integrable (-1)
  have he : Integrable env μ := h.pair_envelope_integrable (-1)
  have hbminus : Integrable bminus μ := h.weighted_energy_integrable (-1)
  have hbplus : Integrable bplus μ := h.weighted_energy_integrable 1
  have hp : ∀ᵐ r ∂μ, 4 * env r ≤ 2 * (bminus r + bplus r) := by
    filter_upwards [h.weight_nonneg] with r hr
    have hpoint := first_harmonic_pairing (w r) (‖c (-1) r‖) (‖c 1 r‖) hr
    dsimp [env, bminus, bplus]
    nlinarith
  have hAbs : |radialPairTerm μ c w (-1)| ≤ ∫ r, env r ∂μ := by
    calc
      |radialPairTerm μ c w (-1)| = ‖∫ r, f r ∂μ‖ := by
        simp [radialPairTerm, f, Real.norm_eq_abs]
      _ ≤ ∫ r, ‖f r‖ ∂μ := norm_integral_le_integral_norm f
      _ ≤ ∫ r, env r ∂μ := integral_mono_ae hf.norm he (by
        filter_upwards [h.weight_nonneg] with r hr
        have hpoint := scalar_mode_pairing (w r) (c (-1) r) (c 1 r) hr
        simpa [f, env] using hpoint)
  have hInt : (∫ r, 4 * env r ∂μ) ≤
      2 * ((∫ r, bminus r ∂μ) + ∫ r, bplus r ∂μ) := by
    calc
      (∫ r, 4 * env r ∂μ) ≤ (∫ r, 2 * (bminus r + bplus r) ∂μ) :=
        integral_mono_ae (he.const_mul 4) ((hbminus.add hbplus).const_mul 2) hp
      _ = 2 * ((∫ r, bminus r ∂μ) + ∫ r, bplus r ∂μ) := by
        rw [integral_const_mul]
        rw [integral_add hbminus hbplus]
  have hScaled : 4 * |radialPairTerm μ c w (-1)| ≤
      2 * ((∫ r, bminus r ∂μ) + ∫ r, bplus r ∂μ) := by
    calc
      4 * |radialPairTerm μ c w (-1)| ≤ 4 * (∫ r, env r ∂μ) :=
        mul_le_mul_of_nonneg_left hAbs (by norm_num)
      _ = ∫ r, 4 * env r ∂μ := by rw [integral_const_mul]
      _ ≤ 2 * ((∫ r, bminus r ∂μ) + ∫ r, bplus r ∂μ) := hInt
  have hbminusEq : radialBTerm μ c w (-1) = ∫ r, bminus r ∂μ := by
    simp [radialBTerm, bminus]
  have hbplusEq : radialBTerm μ c w 1 = ∫ r, bplus r ∂μ := by
    simp [radialBTerm, bplus]
  let firstMap : Bool → ℤ := fun b => if b then 1 else -1
  have hFirstMap : Function.Injective firstMap := by
    intro a b hab
    cases a <;> cases b <;> simp_all [firstMap]
  have hIncluded : (∑' b : Bool, radialBTerm μ c w (firstMap b)) ≤
      ∑' n : ℤ, radialBTerm μ c w n :=
    tsum_comp_le_tsum_of_inj hB (radialBTerm_nonneg h) hFirstMap
  have hEnds : radialBTerm μ c w (-1) + radialBTerm μ c w 1 ≤
      ∑' n : ℤ, radialBTerm μ c w n := by
    simpa [firstMap, tsum_fintype, add_comm] using hIncluded
  calc
    |4 * radialPairTerm μ c w (-1)| = 4 * |radialPairTerm μ c w (-1)| := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    _ ≤ 2 * ((∫ r, bminus r ∂μ) + ∫ r, bplus r ∂μ) := hScaled
    _ = 2 * (radialBTerm μ c w (-1) + radialBTerm μ c w 1) := by
      rw [← hbminusEq, ← hbplusEq]
    _ ≤ 2 * (∑' n : ℤ, radialBTerm μ c w n) :=
      mul_le_mul_of_nonneg_left hEnds (by norm_num)
    _ = radialB μ c w / 2 := by simp [radialB]; ring

theorem radialG_nonneg {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (c : ℤ → α → ℂ) : 0 ≤ radialG μ c := by
  unfold radialG
  exact mul_nonneg (by norm_num) (tsum_nonneg (radialGTerm_nonneg μ c))

set_option maxHeartbeats 1000000 in
/-- The continuous radial-measure form of the full Fourier-mode inequality. -/
theorem radial_spectral_bound {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {c : ℤ → α → ℂ} {w : α → ℝ}
    (h : RadialDomain μ c w)
    (hB : Summable (radialBTerm μ c w))
    (hM : Summable (radialMTerm μ c w))
    (hG : Summable (radialGTerm μ c)) :
    0 ≤ radialG μ c ∧
      |radialDelta μ c w| ≤ radialB μ c w / 2 +
        Real.sqrt (radialM μ c w * radialG μ c / 6) := by
  have hFirst := radial_first_pairing_bound h hB
  have hRest := radial_nonfirst_pairing_bound h hM hG
  constructor
  · exact radialG_nonneg μ c
  · change |4 * (radialPairTerm μ c w (-1) +
      ∑' n : ℤ, if n = -1 then 0 else radialPairTerm μ c w n)| ≤ _
    calc
      |4 * (radialPairTerm μ c w (-1) +
          ∑' n : ℤ, if n = -1 then 0 else radialPairTerm μ c w n)| =
          |4 * radialPairTerm μ c w (-1) +
            4 * (∑' n : ℤ, if n = -1 then 0 else radialPairTerm μ c w n)| := by
              congr 1
              ring
      _ ≤ |4 * radialPairTerm μ c w (-1)| +
            |4 * (∑' n : ℤ, if n = -1 then 0 else radialPairTerm μ c w n)| :=
              abs_add_le _ _
      _ ≤ radialB μ c w / 2 +
            Real.sqrt (radialM μ c w * radialG μ c / 6) := add_le_add hFirst hRest


end
end Landau.Fourier
