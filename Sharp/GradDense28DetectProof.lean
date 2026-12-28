module
public import Sharp.GradDense28Detect
public import Sharp.GradDense28Fourier
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory
open LineDeriv
open Filter Topology
open scoped FourierTransform ComplexInnerProductSpace ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

namespace GradDense28DetectProof

variable {d : ℕ}

abbrev Euclidean (d : ℕ) := EuclideanSpace ℝ (Fin d)

def flipInner (d : ℕ) : Euclidean d →ₗ[ℝ] Euclidean d →ₗ[ℝ] ℝ := -innerₗ (Euclidean d)

def basisVector (i : Fin d) : Euclidean d := EuclideanSpace.basisFun (Fin d) ℝ i

open Landau.Sharp.Dual

theorem pairing_aestronglyMeasurable (μ : Measure (Space d)) (H : Space d → Space d)
    (k : Space d)
    (hHmeas : ∀ i : Fin d, AEStronglyMeasurable (fun x => H x i) μ) :
    AEStronglyMeasurable (fun x => GradDense28.pairing H k x) μ := by
  unfold GradDense28.pairing
  have hh : AEStronglyMeasurable
      (∑ i : Fin d, (fun x : Space d => H x i * k i)) μ :=
    Finset.aestronglyMeasurable_sum Finset.univ fun i hi =>
      (hHmeas i).mul_const (k i)
  apply hh.congr
  filter_upwards [] with x
  simp only [Finset.sum_apply]

theorem pairing_expWeight_integrable (μ : Measure (Space d)) (H : Space d → Space d)
    (k : Space d) (a : ℝ)
    (hHmeas : ∀ i : Fin d, AEStronglyMeasurable (fun x => H x i) μ)
    (hWeight : ∀ i : Fin d, ∀ b : ℝ,
      Integrable (fun x => |H x i| * Real.exp (b * ‖x‖)) μ) :
    Integrable (fun x => |GradDense28.pairing H k x| * Real.exp (a * ‖x‖)) μ := by
  let g : Space d → ℝ := fun x => ∑ i, (|H x i| * Real.exp (a * ‖x‖)) * |k i|
  have hg : Integrable g μ := by
    unfold g
    exact integrable_finsetSum Finset.univ fun i hi => (hWeight i a).mul_const |k i|
  have hp := pairing_aestronglyMeasurable μ H k hHmeas
  have he : AEStronglyMeasurable (fun x : Space d => Real.exp (a * ‖x‖)) μ := by
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_norm)).aestronglyMeasurable
  apply hg.mono' (hp.norm.mul he)
  filter_upwards [] with x
  have hsum := Finset.abs_sum_le_sum_abs (s := Finset.univ) (f := fun i => H x i * k i)
  calc
    ‖|GradDense28.pairing H k x| * Real.exp (a * ‖x‖)‖ =
        |GradDense28.pairing H k x| * Real.exp (a * ‖x‖) := by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (Real.exp_nonneg _))]
    _ ≤ (∑ i, |H x i * k i|) * Real.exp (a * ‖x‖) :=
      mul_le_mul_of_nonneg_right (by simpa [GradDense28.pairing] using hsum) (Real.exp_nonneg _)
    _ = ∑ i, (|H x i| * Real.exp (a * ‖x‖)) * |k i| := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      rw [abs_mul]
      ring

theorem pairing_phaseMoment_integrable_weighted (μ : Measure (Space d))
    (H : Space d → Space d) (k : Space d) (m : ℕ)
    (hHmeas : ∀ i : Fin d, AEStronglyMeasurable (fun x => H x i) μ)
    (hWeight : ∀ i : Fin d, ∀ a : ℝ,
      Integrable (fun x => |H x i| * Real.exp (a * ‖x‖)) μ) :
    Integrable (fun x => GradDense28.pairing H k x * HighLaw28.phase k x ^ m) μ := by
  let K : ℝ := ∑ i, |k i|
  let a : ℝ := (m : ℝ) * K
  have hg := pairing_expWeight_integrable μ H k a hHmeas hWeight
  have hphaseMeas : AEStronglyMeasurable
      (fun x => HighLaw28.phase k x ^ m) μ :=
    ((HighLaw28.phase_smooth k).continuous.pow m).aestronglyMeasurable
  have hp : AEStronglyMeasurable
      (fun x => GradDense28.pairing H k x * HighLaw28.phase k x ^ m) μ := by
    have hp' : AEStronglyMeasurable (fun x => GradDense28.pairing H k x) μ :=
      pairing_aestronglyMeasurable μ H k hHmeas
    exact hp'.mul hphaseMeas
  apply hg.mono' hp
  filter_upwards [] with x
  let Kx : ℝ := K
  have hK : |HighLaw28.phase k x| ≤ Kx * ‖x‖ := by
    simpa [Kx, K] using GradDense28.phase_abs_le k x
  have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
  have hmul := mul_le_mul_of_nonneg_left hK hm
  calc
    ‖GradDense28.pairing H k x * HighLaw28.phase k x ^ m‖ =
        |GradDense28.pairing H k x| * |HighLaw28.phase k x| ^ m := by simp [norm_mul]
    _ ≤ |GradDense28.pairing H k x| * Real.exp ((m : ℝ) * |HighLaw28.phase k x|) :=
      mul_le_mul_of_nonneg_left (GradDense28.pow_le_exp_mul _ (abs_nonneg _) _) (abs_nonneg _)
    _ ≤ |GradDense28.pairing H k x| * Real.exp (a * ‖x‖) := by
      apply mul_le_mul_of_nonneg_left
      · apply Real.exp_le_exp.mpr
        calc
          (m : ℝ) * |HighLaw28.phase k x| ≤ (m : ℝ) * (Kx * ‖x‖) := hmul
          _ = a * ‖x‖ := by dsimp [a, Kx, K]; ring
      · exact abs_nonneg _

def phaseConstant : ℂ := ((2 * Real.pi : ℝ) : ℂ) * Complex.I

def phaseArg (k x : Space d) : ℂ := phaseConstant * (HighLaw28.phase k x : ℂ)

def phaseSeriesTerm (k : Space d) (m : ℕ) (x : Space d) : ℂ :=
  phaseArg k x ^ m / (m.factorial : ℂ)

def taylorTerm (H : Space d → Space d) (k : Space d) (m : ℕ) (x : Space d) : ℂ :=
  (phaseConstant ^ m / (m.factorial : ℂ)) *
    ((GradDense28.pairing H k x * HighLaw28.phase k x ^ m : ℝ) : ℂ)

def taylorPartial (H : Space d → Space d) (k : Space d) (n : ℕ) (x : Space d) : ℂ :=
  ∑ m ∈ Finset.range n, taylorTerm H k m x

theorem taylorTerm_eq (H : Space d → Space d) (k : Space d) (m : ℕ) (x : Space d) :
    taylorTerm H k m x =
      (GradDense28.pairing H k x : ℂ) * phaseSeriesTerm k m x := by
  simp only [taylorTerm, phaseSeriesTerm, phaseArg, phaseConstant,
    Complex.ofReal_mul, Complex.ofReal_pow]
  ring

theorem taylorPartial_eq (H : Space d → Space d) (k : Space d) (n : ℕ) (x : Space d) :
    taylorPartial H k n x = (GradDense28.pairing H k x : ℂ) *
      (∑ m ∈ Finset.range n, phaseSeriesTerm k m x) := by
  calc
    taylorPartial H k n x =
        ∑ m ∈ Finset.range n, (GradDense28.pairing H k x : ℂ) * phaseSeriesTerm k m x := by
          unfold taylorPartial
          apply Finset.sum_congr rfl
          intro m hm
          exact taylorTerm_eq H k m x
    _ = (GradDense28.pairing H k x : ℂ) *
        (∑ m ∈ Finset.range n, phaseSeriesTerm k m x) := by rw [← Finset.mul_sum]

theorem phaseArg_norm (k x : Space d) :
    ‖phaseArg k x‖ = (2 * Real.pi) * |HighLaw28.phase k x| := by
  simp [phaseArg, phaseConstant, Complex.norm_real, Complex.norm_I,
    Real.norm_eq_abs]

theorem phaseSeriesPartial_norm_le (k x : Space d) (n : ℕ) :
    ‖∑ m ∈ Finset.range n, phaseSeriesTerm k m x‖ ≤ Real.exp ‖phaseArg k x‖ := by
  calc
    ‖∑ m ∈ Finset.range n, phaseSeriesTerm k m x‖ ≤
        ∑ m ∈ Finset.range n, ‖phaseSeriesTerm k m x‖ := norm_sum_le _ _
    _ = ∑ m ∈ Finset.range n, ‖phaseArg k x‖ ^ m / (m.factorial : ℝ) := by
      apply Finset.sum_congr rfl
      intro m hm
      simp [phaseSeriesTerm]
    _ ≤ Real.exp ‖phaseArg k x‖ := Real.sum_le_exp_of_nonneg (norm_nonneg _) _

theorem taylorTerm_integrable (μ : Measure (Space d)) (H : Space d → Space d)
    (k : Space d) (m : ℕ)
    (hHmeas : ∀ i : Fin d, AEStronglyMeasurable (fun x => H x i) μ)
    (hWeight : ∀ i : Fin d, ∀ a : ℝ,
      Integrable (fun x => |H x i| * Real.exp (a * ‖x‖)) μ) :
    Integrable (taylorTerm H k m) μ := by
  have hreal := pairing_phaseMoment_integrable_weighted μ H k m hHmeas hWeight
  exact hreal.ofReal.const_mul (phaseConstant ^ m / (m.factorial : ℂ))

theorem taylorTerm_integral_zero (μ : Measure (Space d)) (H : Space d → Space d)
    (k : Space d) (m : ℕ)
    (hPoly : ∀ (n : ℕ) (f : Space d → ℝ), Poly n f →
      ∫ x, ∑ i, H x i * D i f x ∂μ = 0) :
    ∫ x, taylorTerm H k m x ∂μ = 0 := by
  have hm := GradDense28.pairing_phaseMoment_zero μ H k m hPoly
  change ∫ x, (phaseConstant ^ m / (m.factorial : ℂ)) *
      ((GradDense28.pairing H k x * HighLaw28.phase k x ^ m : ℝ) : ℂ) ∂μ = 0
  rw [integral_const_mul]
  rw [integral_complex_ofReal, hm]
  simp

theorem taylorPartial_integrable (μ : Measure (Space d)) (H : Space d → Space d)
    (k : Space d) (n : ℕ)
    (hHmeas : ∀ i : Fin d, AEStronglyMeasurable (fun x => H x i) μ)
    (hWeight : ∀ i : Fin d, ∀ a : ℝ,
      Integrable (fun x => |H x i| * Real.exp (a * ‖x‖)) μ) :
    Integrable (taylorPartial H k n) μ := by
  unfold taylorPartial
  exact integrable_finsetSum (Finset.range n) fun m hm =>
    taylorTerm_integrable μ H k m hHmeas hWeight

theorem taylorPartial_integral_zero (μ : Measure (Space d)) (H : Space d → Space d)
    (k : Space d) (n : ℕ)
    (hHmeas : ∀ i : Fin d, AEStronglyMeasurable (fun x => H x i) μ)
    (hWeight : ∀ i : Fin d, ∀ a : ℝ,
      Integrable (fun x => |H x i| * Real.exp (a * ‖x‖)) μ)
    (hPoly : ∀ (q : ℕ) (f : Space d → ℝ), Poly q f →
      ∫ x, ∑ i, H x i * D i f x ∂μ = 0) :
    ∫ x, taylorPartial H k n x ∂μ = 0 := by
  change ∫ x, ∑ m ∈ Finset.range n, taylorTerm H k m x ∂μ = 0
  rw [integral_finsetSum (Finset.range n)
    (fun m hm => taylorTerm_integrable μ H k m hHmeas hWeight)]
  apply Finset.sum_eq_zero
  intro m hm
  exact taylorTerm_integral_zero μ H k m hPoly

theorem pairing_character_integral_zero (μ : Measure (Space d)) (H : Space d → Space d)
    (k : Space d)
    (hHmeas : ∀ i : Fin d, AEStronglyMeasurable (fun x => H x i) μ)
    (hWeight : ∀ i : Fin d, ∀ a : ℝ,
      Integrable (fun x => |H x i| * Real.exp (a * ‖x‖)) μ)
    (hPoly : ∀ (q : ℕ) (f : Space d → ℝ), Poly q f →
      ∫ x, ∑ i, H x i * D i f x ∂μ = 0) :
    ∫ x, (GradDense28.pairing H k x : ℂ) * Complex.exp (phaseArg k x) ∂μ = 0 := by
  let K : ℝ := ∑ i, |k i|
  let A : ℝ := (2 * Real.pi) * K
  let B : Space d → ℝ := fun x => |GradDense28.pairing H k x| * Real.exp (A * ‖x‖)
  have hB : Integrable B μ := by
    exact pairing_expWeight_integrable μ H k A hHmeas hWeight
  have hBound : ∀ n, ∀ᵐ x ∂μ,
      ‖taylorPartial H k n x‖ ≤ B x := by
    intro n
    filter_upwards [] with x
    rw [taylorPartial_eq]
    have hK : |HighLaw28.phase k x| ≤ K * ‖x‖ := by
      simpa [K] using GradDense28.phase_abs_le k x
    have harg : ‖phaseArg k x‖ ≤ A * ‖x‖ := by
      rw [phaseArg_norm]
      calc
        (2 * Real.pi) * |HighLaw28.phase k x| ≤ (2 * Real.pi) * (K * ‖x‖) :=
          mul_le_mul_of_nonneg_left hK (by positivity)
        _ = A * ‖x‖ := by dsimp [A]; ring
    calc
      ‖(GradDense28.pairing H k x : ℂ) *
          (∑ m ∈ Finset.range n, phaseSeriesTerm k m x)‖ =
          |GradDense28.pairing H k x| *
            ‖∑ m ∈ Finset.range n, phaseSeriesTerm k m x‖ := by simp
      _ ≤ |GradDense28.pairing H k x| * Real.exp ‖phaseArg k x‖ :=
        mul_le_mul_of_nonneg_left (phaseSeriesPartial_norm_le k x n) (abs_nonneg _)
      _ ≤ B x := by
        dsimp [B]
        apply mul_le_mul_of_nonneg_left
        exact Real.exp_le_exp.mpr harg
        exact abs_nonneg _
  have hLim : ∀ᵐ x ∂μ, Tendsto (fun n => taylorPartial H k n x) atTop
      (𝓝 ((GradDense28.pairing H k x : ℂ) * Complex.exp (phaseArg k x))) := by
    filter_upwards [] with x
    have hseries0 := (NormedSpace.expSeries_div_hasSum_exp (phaseArg k x)).tendsto_sum_nat
    have hseries : Tendsto (fun n => ∑ m ∈ Finset.range n, phaseSeriesTerm k m x) atTop
        (𝓝 (Complex.exp (phaseArg k x))) := by
      simpa only [phaseSeriesTerm, ← Complex.exp_eq_exp_ℂ] using hseries0
    have hmul : Tendsto (fun n =>
        (GradDense28.pairing H k x : ℂ) *
          (∑ m ∈ Finset.range n, phaseSeriesTerm k m x)) atTop
        (𝓝 ((GradDense28.pairing H k x : ℂ) * Complex.exp (phaseArg k x))) :=
      tendsto_const_nhds.mul hseries
    convert hmul using 1
    funext n
    exact taylorPartial_eq H k n x
  have hDCT := tendsto_integral_of_dominated_convergence B
    (fun n => (taylorPartial_integrable μ H k n hHmeas hWeight).aestronglyMeasurable)
    hB hBound hLim
  have hzero : Tendsto (fun n => ∫ x, taylorPartial H k n x ∂μ) atTop (𝓝 0) := by
    have heq : (fun n => ∫ x, taylorPartial H k n x ∂μ) = fun _ => 0 := by
      funext n
      exact taylorPartial_integral_zero μ H k n hHmeas hWeight hPoly
    rw [heq]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique hDCT hzero

theorem weakDivergence_zero_of_fourier (μ : Measure (Euclidean d))
    (H : Euclidean d → Space d) (φ : SchwartzMap (Euclidean d) ℂ)
    [SigmaFinite μ]
    (hH : ∀ i : Fin d, Integrable (fun x => (H x i : ℂ)) μ)
    (hChar : ∀ ξ : Euclidean d,
      ∑ i : Fin d, (ξ i : ℂ) *
        VectorFourier.fourierIntegral Real.fourierChar μ (flipInner d)
          (fun x => (H x i : ℂ)) ξ = 0) :
    ∫ x, ∑ i : Fin d, (H x i : ℂ) *
      (∂_{basisVector i} φ x) ∂μ = 0 := by
  let g : Fin d → SchwartzMap (Euclidean d) ℂ := fun i =>
    phaseConstant • SchwartzMap.smulLeftCLM ℂ
      (inner ℝ · (basisVector i)) (𝓕 φ)
  have hL : Continuous (fun p : Euclidean d × Euclidean d =>
      (flipInner d) p.1 p.2) := by
    change Continuous (fun p : Euclidean d × Euclidean d => -inner ℝ p.1 p.2)
    fun_prop
  have hFtop : ∀ i : Fin d, MemLp
      (VectorFourier.fourierIntegral Real.fourierChar μ (flipInner d)
        (fun x => (H x i : ℂ))) ∞ volume := by
    intro i
    have hcont := VectorFourier.fourierIntegral_continuous
      Real.continuous_fourierChar hL (hH i)
    have hnorm (ξ : Euclidean d) :=
      VectorFourier.norm_fourierIntegral_le_integral_norm Real.fourierChar μ
        (flipInner d) (fun x => (H x i : ℂ)) ξ
    exact memLp_top_of_bound hcont.aestronglyMeasurable
      (∫ x, ‖(H x i : ℂ)‖ ∂μ) (Eventually.of_forall hnorm)
  have hleftInt : ∀ i : Fin d, Integrable
      (fun ξ => VectorFourier.fourierIntegral Real.fourierChar μ (flipInner d)
        (fun x => (H x i : ℂ)) ξ • g i ξ) volume := by
    intro i
    have hh := (g i).integrable.smul_of_top_left (hFtop i)
    convert hh using 1
    ext ξ
    simp [smul_eq_mul, mul_comm]
  have hFubini : ∀ i : Fin d,
      (∫ ξ, VectorFourier.fourierIntegral Real.fourierChar μ (flipInner d)
        (fun x => (H x i : ℂ)) ξ • g i ξ ∂volume) =
      ∫ x, (H x i : ℂ) •
        VectorFourier.fourierIntegral Real.fourierChar volume (flipInner d).flip
          (g i) x ∂μ := by
    intro i
    exact VectorFourier.integral_fourierIntegral_smul_eq_flip
      Real.continuous_fourierChar hL (hH i) (g i).integrable
  have hInv : ∀ i : Fin d, ∀ x : Euclidean d,
      VectorFourier.fourierIntegral Real.fourierChar volume (flipInner d).flip
        (g i) x = ∂_{basisVector i} φ x := by
    intro i x
    have hline : ∂_{basisVector i} φ = 𝓕⁻ (g i) := by
      rw [← FourierPair.fourierInv_fourier_eq
        (E := SchwartzMap (Euclidean d) ℂ)
        (F := SchwartzMap (Euclidean d) ℂ) φ]
      calc
        ∂_{basisVector i} (𝓕⁻ (𝓕 φ)) =
            𝓕⁻ ((2 * Real.pi * Complex.I) •
              SchwartzMap.smulLeftCLM ℂ (inner ℝ · (basisVector i)) (𝓕 φ)) :=
          SchwartzMap.lineDerivOp_fourierInv_eq (𝓕 φ) (basisVector i)
        _ = 𝓕⁻ (g i) := by congr 1; simp [g, phaseConstant]
    rw [hline]
    have hco : (𝓕⁻ (g i)) x = 𝓕⁻ ((g i : Euclidean d → ℂ)) x :=
      congrFun (SchwartzMap.fourierInv_coe (g i)) x
    rw [hco, Real.fourierInv_eq (g i : Euclidean d → ℂ) x]
    simp [VectorFourier.fourierIntegral, flipInner, real_inner_comm]
  have hsumEval : ∀ ξ : Euclidean d,
      ∑ i : Fin d,
        VectorFourier.fourierIntegral Real.fourierChar μ (flipInner d)
          (fun x => (H x i : ℂ)) ξ • g i ξ = 0 := by
    intro ξ
    calc
      ∑ i : Fin d,
          VectorFourier.fourierIntegral Real.fourierChar μ (flipInner d)
            (fun x => (H x i : ℂ)) ξ • g i ξ =
        ∑ i : Fin d,
          phaseConstant * (𝓕 φ ξ) *
            ((ξ i : ℂ) * VectorFourier.fourierIntegral Real.fourierChar μ
              (flipInner d) (fun x => (H x i : ℂ)) ξ) := by
          apply Finset.sum_congr rfl
          intro i hi
          have ht : (inner ℝ · (basisVector i)).HasTemperateGrowth := by fun_prop
          have hgi : (g i) ξ = phaseConstant *
              (inner ℝ ξ (basisVector i) * (𝓕 φ) ξ) := by
            simp [g, smul_eq_mul, SchwartzMap.smulLeftCLM_apply_apply ht]
          rw [hgi]
          have hcoord : inner ℝ ξ (basisVector i) = ξ i := by
            simpa [basisVector] using
              (EuclideanSpace.inner_basisFun_real (ι := Fin d) ξ i)
          rw [hcoord]
          ring
      _ = phaseConstant * (𝓕 φ ξ) *
          (∑ i : Fin d, (ξ i : ℂ) *
            VectorFourier.fourierIntegral Real.fourierChar μ (flipInner d)
              (fun x => (H x i : ℂ)) ξ) := by rw [Finset.mul_sum]
      _ = 0 := by rw [hChar ξ]; simp
  have hsumLeft :
      ∑ i : Fin d, (∫ ξ,
        VectorFourier.fourierIntegral Real.fourierChar μ (flipInner d)
          (fun x => (H x i : ℂ)) ξ • g i ξ ∂volume) = 0 := by
    rw [← integral_finsetSum Finset.univ (fun i hi => hleftInt i)]
    have hfun : (fun ξ : Euclidean d =>
        ∑ i : Fin d,
          VectorFourier.fourierIntegral Real.fourierChar μ (flipInner d)
            (fun x => (H x i : ℂ)) ξ • g i ξ) = fun _ => 0 := by
      funext ξ
      exact hsumEval ξ
    rw [hfun, integral_zero]
  have hrightInt : ∀ i : Fin d, Integrable
      (fun x => (H x i : ℂ) * (∂_{basisVector i} φ x)) μ := by
    intro i
    let dφ : SchwartzMap (Euclidean d) ℂ := ∂_{basisVector i} φ
    have hderivTop : MemLp dφ ∞ μ :=
      memLp_top_of_bound
        dφ.continuous.aestronglyMeasurable
        ((SchwartzMap.seminorm ℝ 0 0) dφ)
        (Eventually.of_forall fun x =>
          SchwartzMap.norm_le_seminorm ℝ dφ x)
    have hh := (hH i).smul_of_top_right hderivTop
    convert hh using 1
    ext x
    simp [dφ, smul_eq_mul, mul_comm]
  calc
    ∫ x, ∑ i : Fin d, (H x i : ℂ) *
        (∂_{basisVector i} φ x) ∂μ =
      ∑ i : Fin d, ∫ x, (H x i : ℂ) *
        (∂_{basisVector i} φ x) ∂μ :=
      integral_finsetSum Finset.univ (fun i hi => hrightInt i)
    _ = ∑ i : Fin d, ∫ ξ,
        VectorFourier.fourierIntegral Real.fourierChar μ (flipInner d)
          (fun x => (H x i : ℂ)) ξ • g i ξ ∂volume := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [hFubini i]
        apply integral_congr_ae
        filter_upwards [] with x
        rw [hInv i x]
        simp [smul_eq_mul]
    _ = 0 := hsumLeft

theorem weakDivergence_zero_of_fourier_smoothCompact (μ : Measure (Euclidean d))
    (H : Euclidean d → Space d) [SigmaFinite μ]
    (hH : ∀ i : Fin d, Integrable (fun x => (H x i : ℂ)) μ)
    (hChar : ∀ ξ : Euclidean d,
      ∑ i : Fin d, (ξ i : ℂ) *
        VectorFourier.fourierIntegral Real.fourierChar μ (flipInner d)
          (fun x => (H x i : ℂ)) ξ = 0)
    (φ : Euclidean d → ℂ) (hφ : ContDiff ℝ ∞ φ) (hcompact : HasCompactSupport φ) :
    ∫ x, ∑ i : Fin d, (H x i : ℂ) * fderiv ℝ φ x (basisVector i) ∂μ = 0 := by
  let ψ : SchwartzMap (Euclidean d) ℂ := hcompact.toSchwartzMap hφ
  have h := weakDivergence_zero_of_fourier μ H ψ hH hChar
  convert h using 1
  apply integral_congr_ae
  filter_upwards [] with x
  apply Finset.sum_congr rfl
  intro i hi
  simp only [SchwartzMap.lineDerivOp_apply_eq_fderiv, ψ]
  rfl

end GradDense28DetectProof
end
end Landau.Sharp
