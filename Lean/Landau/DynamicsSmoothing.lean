module

public import Landau.RootJensen
public import Landau.Prepared
public import Landau.SmoothedPDE
public import Landau.WeakProduct
public import Landau.Jets
public import Landau.UnboundedTests
public import Landau.Recovery

@[expose] public section

/-!
# Gaussian smoothing identities for Fisher information

The first step is a weighted integration by parts against the kernel.  It
expresses the derivative of the smoothed density using the input score.  The
root formulation then makes Cauchy--Schwarz apply channel by channel.
-/

namespace Landau.Dynamics

open MeasureTheory Filter Topology
open Landau.Velocity
open scoped RealInnerProductSpace ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

variable {d : ℕ} {u : Space d → ℝ}

/-- Integration by parts transfers a coordinate derivative from the input
probability density to the Gaussian kernel. -/
theorem kernel_score_identity (h : Prepared u) [IsProbabilityMeasure (law u)]
    (i : Fin d) (x : Space d) (r : ℝ) {s : ℝ} (hs : 0 < s) :
    (∫ y, kernel r s x y * D i u y ∂law u) =
      r * D i (mix (law u) r s) x := by
  have hkernel : Integrable (kernel r s x) (law u) :=
    integrable_kernel_right x r (law u) hs
  have hscore : Integrable (D i u) (law u) :=
    (h.score i).integrable (by norm_num)
  have hmul' : Integrable (fun y => kernel r s x y * D i u y) (law u) := by
    apply hscore.bdd_mul ((smooth_kernel_right x r s).continuous.aestronglyMeasurable)
      (c := (Real.sqrt (Real.pi * (2*s)))⁻¹ ^ d)
    filter_upwards with y
    rw [Real.norm_eq_abs, abs_of_pos (kernel_pos x y r hs)]
    exact gauss_bound _ hs
  have hmul : Integrable (fun y => D i u y * kernel r s x y) (law u) :=
    hmul'.congr (ae_of_all _ fun y => mul_comm _ _)
  have hDx : Integrable
      (fun y => D i (fun z => kernel r s z y) x) (law u) := by
    convert ((GaussTerm.normal hs).partialD i).affine_integrable (law u) x r using 1
    funext y
    exact D_translate i x (r • y) (smooth_gauss s)
  have hDy : Integrable (fun y => D i (kernel r s x) y) (law u) := by
    have hc := hDx.const_mul (-r)
    convert hc using 1
    funext y
    exact D_kernel_right i x y r s
  have hsum : Integrable
      (fun y => D i (kernel r s x) y + D i u y * kernel r s x y) (law u) :=
    hDy.add hmul
  have hcancel := cartesian i h.smooth (smooth_kernel_right x r s) hkernel
  have hz := hcancel.integral h.smooth hsum
  rw [integral_add hDy hmul] at hz
  have hderiv : (∫ y, D i (kernel r s x) y ∂law u) =
      -r * D i (mix (law u) r s) x := by
    calc
      (∫ y, D i (kernel r s x) y ∂law u) =
          ∫ y, -r * D i (fun z => kernel r s z y) x ∂law u :=
            integral_congr_ae (ae_of_all _ fun y => D_kernel_right i x y r s)
      _ = -r * ∫ y, D i (fun z => kernel r s z y) x ∂law u := by
        rw [integral_const_mul]
      _ = -r * D i (mix (law u) r s) x := by
        rw [(mean_D_kernel x (law u) r i hs).value]
  rw [hderiv] at hz
  have hcomm : (∫ y, D i u y * kernel r s x y ∂law u) =
      ∫ y, kernel r s x y * D i u y ∂law u :=
    integral_congr_ae (ae_of_all _ fun y => mul_comm _ _)
  rw [hcomm] at hz
  linarith

/-! The weak square rule is tested first against compact radial truncations.
The boundedness hypotheses let dominated convergence remove the truncation,
which is the point needed for a Gaussian test that does not have compact
support. -/

theorem WeakGradient.square_parts_bounded_test
    {ρ : Space d → ℝ} (hρ : Density ρ) (G : VectorField d)
    (hG : WeakGradient (sqrtDensity ρ) G)
    (hGi : ∀ j, MemLp (fun x => G x j) 2 volume)
    (i : Fin d) (φ : Space d → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (Cφ Cder : ℝ)
    (hφB : ∀ x, |φ x| ≤ Cφ) (hφ'DB : ∀ x, |D i φ x| ≤ Cder) :
    (∫ x, 2 * sqrtDensity ρ x * G x i * φ x) =
      -∫ x, ρ x * D i φ x := by
  have hroot := hρ.sqrt_mem
  have hpair : Integrable (fun x => sqrtDensity ρ x * G x i) :=
    hroot.integrable_mul (hGi i)
  have hcutD : ∃ C : ℝ, ∀ n x, |D i (cut n) x| ≤ C := by
    obtain ⟨C,hC⟩ := D_cut_bound (d := d)
    exact ⟨C, fun n x => hC i n x⟩
  obtain ⟨Ccut,hCcut⟩ := hcutD
  have hcutC : 0 ≤ Ccut := (abs_nonneg (D i (cut 0) 0)).trans (hCcut 0 0)
  let left (n : ℕ) (x : Space d) :=
    2 * sqrtDensity ρ x * G x i * (cut n x * φ x)
  let edge (n : ℕ) (x : Space d) := ρ x * (D i (cut n) x * φ x)
  let bulk (n : ℕ) (x : Space d) := ρ x * (cut n x * D i φ x)
  let target (x : Space d) := ρ x * D i φ x
  have hleft_int (n : ℕ) : Integrable (left n) := by
    have ht := hpair.bdd_mul ((smooth_cut n).continuous.mul hφ.continuous).aestronglyMeasurable
      (c := Cφ)
    have hb : ∀ x, |cut n x * φ x| ≤ Cφ := by
      intro x
      rw [abs_mul]
      have hc : |cut n x| ≤ 1 := by
        rw [cut, abs_of_nonneg bump.nonneg]
        exact bump.le_one
      calc
        |cut n x| * |φ x| ≤ 1*Cφ :=
          mul_le_mul hc (hφB x) (abs_nonneg _) (by norm_num)
        _ = Cφ := by ring
    have ht' := ht (ae_of_all _ fun x => by
      simpa only [Real.norm_eq_abs, Pi.mul_apply] using hb x)
    have hscaled := ht'.const_mul 2
    exact hscaled.congr (ae_of_all _ fun x => by
      dsimp [left]
      ring)
  have hedge_int (n : ℕ) : Integrable (edge n) := by
    have hbdd : ∀ x, |D i (cut n) x * φ x| ≤ Ccut*Cφ := fun x => by
      rw [abs_mul]
      exact (mul_le_mul (hCcut n x) (hφB x) (abs_nonneg _) hcutC).trans_eq (by ring)
    have ht := hρ.integrable.bdd_mul
      (((smooth_D i (smooth_cut n)).continuous.mul hφ.continuous).aestronglyMeasurable)
      (c := Ccut*Cφ)
    have ht' := ht (ae_of_all _ fun x => by
      simpa [Real.norm_eq_abs, edge, mul_assoc] using hbdd x)
    exact ht'.congr (ae_of_all _ fun x => by dsimp [edge]; ring)
  have hbulk_int (n : ℕ) : Integrable (bulk n) := by
    have hbdd : ∀ x, |cut n x * D i φ x| ≤ Cder := fun x => by
      rw [abs_mul]
      have hc : |cut n x| ≤ 1 := by
        rw [cut, abs_of_nonneg bump.nonneg]
        exact bump.le_one
      calc
        |cut n x| * |D i φ x| ≤ 1*Cder :=
          mul_le_mul hc (hφ'DB x) (abs_nonneg _) (by norm_num)
        _ = Cder := by ring
    have ht := hρ.integrable.bdd_mul
      (((smooth_cut n).continuous.mul (smooth_D i hφ).continuous).aestronglyMeasurable)
      (c := Cder)
    have ht' := ht (ae_of_all _ fun x => by
      simpa [Real.norm_eq_abs, bulk, mul_assoc] using hbdd x)
    exact ht'.congr (ae_of_all _ fun x => by dsimp [bulk]; ring)
  have htarget_int : Integrable target := by
    have hbdd : ∀ x, |D i φ x| ≤ Cder := hφ'DB
    have ht := hρ.integrable.bdd_mul ((smooth_D i hφ).continuous.aestronglyMeasurable)
      (c := Cder)
    have ht' := ht (ae_of_all _ fun x => by
      simpa [Real.norm_eq_abs, target, mul_comm] using hbdd x)
    exact ht'.congr (ae_of_all _ fun x => by dsimp [target]; ring)
  have hparts (n : ℕ) : (∫ x, left n x) = -((∫ x, edge n x) + ∫ x, bulk n x) := by
    have hp := hG.square_parts hroot hGi i (fun x => cut n x * φ x)
      ((smooth_cut n).mul hφ) ((cut_compact n).mul_right (f' := φ))
    have hder (x : Space d) :
        D i (fun y => cut n y * φ y) x =
          D i (cut n) x * φ x + cut n x * D i φ x :=
      D_mul i x (smooth_cut n) hφ
    have heq : (fun x => sqrtDensity ρ x ^ 2 *
        D i (fun y => cut n y * φ y) x) = fun x => edge n x + bulk n x := by
      funext x
      change (Real.sqrt (ρ x))^2 * D i (fun y => cut n y * φ y) x = _
      rw [hder x, Real.sq_sqrt (hρ.nonneg x)]
      dsimp [edge,bulk]
      ring
    rw [heq, integral_add (hedge_int n) (hbulk_int n)] at hp
    simpa [left, mul_assoc] using hp
  have hleft_tend : Tendsto (fun n => ∫ x, left n x) atTop
      (𝓝 (∫ x, 2 * sqrtDensity ρ x * G x i * φ x)) := by
    refine tendsto_integral_of_dominated_convergence
      (F := left) (f := fun x => 2 * sqrtDensity ρ x * G x i * φ x)
      (fun x => 2*Cφ*|sqrtDensity ρ x * G x i|)
      (fun n => (hleft_int n).aestronglyMeasurable)
      (hpair.norm.const_mul (2*Cφ)) ?_ ?_
    · intro n
      filter_upwards with x
      change |2 * sqrtDensity ρ x * G x i * (cut n x * φ x)| ≤
        2*Cφ*|sqrtDensity ρ x * G x i|
      have hc : |cut n x| ≤ 1 := by
        rw [cut, abs_of_nonneg bump.nonneg]
        exact bump.le_one
      calc
        |2 * sqrtDensity ρ x * G x i * (cut n x * φ x)| =
            2 * |sqrtDensity ρ x * G x i| * (|cut n x| * |φ x|) := by
          have he : 2 * sqrtDensity ρ x * G x i * (cut n x*φ x) =
              2*(sqrtDensity ρ x*G x i)*(cut n x*φ x) := by ring
          rw [he]
          simp only [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
        _ ≤ 2 * |sqrtDensity ρ x * G x i| * (1*Cφ) := by
          have hm := mul_le_mul hc (hφB x) (abs_nonneg _) (by norm_num)
          have hpos : 0 ≤ 2*|sqrtDensity ρ x * G x i| := by positivity
          have hh := mul_le_mul_of_nonneg_left hm hpos
          simpa [abs_mul, mul_assoc] using hh
        _ = 2*Cφ*|sqrtDensity ρ x * G x i| := by ring
    · exact ae_of_all _ fun x => by
        have ht := (cut_limit x).mul_const (2*sqrtDensity ρ x*G x i*φ x)
        have heq : ∀ n, cut n x *
            (2*sqrtDensity ρ x*G x i*φ x) = left n x := by
          intro n
          dsimp [left]
          ring
        have hh := Tendsto.congr' (Eventually.of_forall heq) ht
        simpa only [one_mul] using hh
  have hedge_tend : Tendsto (fun n => ∫ x, edge n x) atTop (𝓝 0) := by
    rw [← integral_zero]
    refine tendsto_integral_of_dominated_convergence
      (F := edge) (f := fun _ => (0:ℝ))
      (fun x => Ccut*Cφ*|ρ x|)
      (fun n => (hedge_int n).aestronglyMeasurable)
      (hρ.integrable.norm.const_mul (Ccut*Cφ)) ?_ ?_
    · intro n
      filter_upwards with x
      change |ρ x * (D i (cut n) x * φ x)| ≤ Ccut*Cφ*|ρ x|
      rw [abs_mul,abs_mul]
      calc
        |ρ x| * (|D i (cut n) x| * |φ x|) ≤ |ρ x| * (Ccut*Cφ) := by
          have hm := mul_le_mul (hCcut n x) (hφB x) (abs_nonneg _) hcutC
          exact mul_le_mul_of_nonneg_left hm (abs_nonneg _)
        _ = Ccut*Cφ*|ρ x| := by ring
    · exact ae_of_all _ fun x => by
        have ht := (D_cut_limit i x).mul_const (φ x*ρ x)
        have heq : ∀ n, D i (cut n) x * (φ x*ρ x) = edge n x := by
          intro n
          dsimp [edge]
          ring
        have hh := Tendsto.congr' (Eventually.of_forall heq) ht
        simpa only [zero_mul] using hh
  have hbulk_tend : Tendsto (fun n => ∫ x, bulk n x) atTop
      (𝓝 (∫ x, target x)) := by
    refine tendsto_integral_of_dominated_convergence
      (F := bulk) (f := target)
      (fun x => Cder*|ρ x|)
      (fun n => (hbulk_int n).aestronglyMeasurable)
      (hρ.integrable.norm.const_mul Cder) ?_ ?_
    · intro n
      filter_upwards with x
      change |ρ x * (cut n x * D i φ x)| ≤ Cder*|ρ x|
      rw [abs_mul,abs_mul]
      have hc : |cut n x| ≤ 1 := by
        rw [cut, abs_of_nonneg bump.nonneg]
        exact bump.le_one
      calc
        |ρ x| * (|cut n x| * |D i φ x|) ≤ |ρ x| * (1*Cder) := by
          have hm := mul_le_mul hc (hφ'DB x) (abs_nonneg _) (by norm_num)
          exact mul_le_mul_of_nonneg_left hm (abs_nonneg _)
        _ = Cder*|ρ x| := by ring
    · exact ae_of_all _ fun x => by
        have ht := (cut_limit x).mul_const (D i φ x*ρ x)
        have heq : ∀ n, cut n x * (D i φ x*ρ x) = bulk n x := by
          intro n
          dsimp [bulk]
          ring
        have hh := Tendsto.congr' (Eventually.of_forall heq) ht
        simpa [target, mul_assoc, mul_left_comm, mul_comm] using hh
  have hsumlim := (hedge_tend.add hbulk_tend).neg
  have hleft_eq : (fun n => ∫ x, left n x) =ᶠ[atTop]
      fun n => -((∫ x, edge n x) + ∫ x, bulk n x) :=
    Filter.Eventually.of_forall hparts
  have hfinal := Tendsto.congr' hleft_eq.symm hsumlim
  have hfinal' := tendsto_nhds_unique hleft_tend hfinal
  simpa [target] using hfinal'

private theorem density_integral {ρ : Space d → ℝ} (hρ : Density ρ)
    (f : Space d → ℝ) :
    (∫ x, f x ∂densityMeasure ρ) = ∫ x, ρ x * f x := by
  unfold densityMeasure
  rw [integral_withDensity_eq_integral_toReal_smul₀
    hρ.integrable.aemeasurable.ennreal_ofReal
    (ae_of_all _ fun x => ENNReal.ofReal_lt_top) f]
  apply integral_congr_ae
  filter_upwards with x
  simp only [ENNReal.toReal_ofReal (hρ.nonneg x), smul_eq_mul]

/-- The derivative of a Gaussian average can be represented by the weak
derivative of the square root, after cutoff removal. -/
theorem weak_kernel_coordinate_identity
    {ρ : Space d → ℝ} (hρ : Density ρ) (hs0 : Standard (densityMeasure ρ))
    (G : VectorField d) (hG : WeakGradient (sqrtDensity ρ) G)
    (hG₂ : ∀ j, MemLp (fun x => G x j) 2 volume)
    (i : Fin d) (x : Space d) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    (∫ y, kernel r s x y * (sqrtDensity ρ y * G y i)) =
      (r/2) * D i (mix (densityMeasure ρ) r s) x := by
  obtain ⟨C,hC,hDb⟩ := ((GaussTerm.normal (d := d) hs).partialD i).bounded
  let φ : Space d → ℝ := kernel r s x
  let Cφ : ℝ := (Real.sqrt (Real.pi*(2*s)))⁻¹ ^ d
  let Cder : ℝ := |r| * C
  have hCder : 0 ≤ Cder := by positivity
  have hφ : ContDiff ℝ ∞ φ := smooth_kernel_right x r s
  have hφB (y : Space d) : |φ y| ≤ Cφ := by
    dsimp [φ,Cφ]
    rw [abs_of_pos (kernel_pos x y r hs)]
    exact gauss_bound _ hs
  have hφD (y : Space d) : |D i φ y| ≤ Cder := by
    dsimp [φ,Cder]
    rw [D_kernel_right i x y r s, abs_mul, abs_neg]
    have ht := hDb (x-r • y)
    have he : D i (fun z => kernel r s z y) x = D i (gauss s) (x-r • y) :=
      D_translate i x (r • y) (smooth_gauss s)
    rw [he]
    simpa only [Real.norm_eq_abs] using mul_le_mul_of_nonneg_left ht (abs_nonneg r)
  have hparts := WeakGradient.square_parts_bounded_test hρ G hG hG₂ i φ hφ Cφ Cder
    hφB hφD
  have hmeasure : IsProbabilityMeasure (densityMeasure ρ) := hs0.prob
  let := hmeasure
  have hderiv :
      (∫ y, ρ y * D i (fun z => kernel r s z y) x) =
        D i (mix (densityMeasure ρ) r s) x := by
    rw [← density_integral hρ (fun y => D i (fun z => kernel r s z y) x)]
    exact (mean_D_kernel x (densityMeasure ρ) r i hs).value
  have hkernelEq : ∀ y, D i φ y = -r * D i (fun z => kernel r s z y) x :=
    fun y => D_kernel_right i x y r s
  have hright : (∫ y, ρ y * D i φ y) =
      -r * ∫ y, ρ y * D i (fun z => kernel r s z y) x := by
    calc
      (∫ y, ρ y * D i φ y) =
          ∫ y, ρ y * (-r * D i (fun z => kernel r s z y) x) :=
        integral_congr_ae (ae_of_all _ fun y => by
          change ρ y * D i φ y = _
          rw [hkernelEq y])
      _ = ∫ y, -r * (ρ y * D i (fun z => kernel r s z y) x) :=
        integral_congr_ae (ae_of_all _ fun y => by ring)
      _ = -r * ∫ y, ρ y * D i (fun z => kernel r s z y) x := by
        rw [integral_const_mul]
  have hparts' : (∫ y, 2 * sqrtDensity ρ y * G y i * φ y) =
      r * D i (mix (densityMeasure ρ) r s) x := by
    rw [hparts, hright, hderiv]
    ring
  have hcomm : (∫ y, 2 * sqrtDensity ρ y * G y i * φ y) =
      2 * ∫ y, kernel r s x y * (sqrtDensity ρ y * G y i) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with y
    dsimp [φ]
    ring
  rw [hcomm] at hparts'
  nlinarith

/-- Fisher information contracts under the Gaussian average when the input
root has a weak coordinate derivative. -/
theorem weak_coordinate_fisher_bound
    {ρ : Space d → ℝ} (hρ : Density ρ) (hs0 : Standard (densityMeasure ρ))
    (G : VectorField d) (hG : WeakGradient (sqrtDensity ρ) G)
    (hG₂ : ∀ j, MemLp (fun x => G x j) 2 volume)
    (i : Fin d) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    info (logMix (densityMeasure ρ) r s) i ≤
      4 * (∫ x, G x i ^ 2) / r^2 := by
  let μ := densityMeasure ρ
  have hprob : IsProbabilityMeasure μ := by dsimp [μ]; exact hs0.prob
  let : IsProbabilityMeasure μ := hprob
  have hmi (x : Space d) : 0 < mix μ r s x := mix_pos x r μ hs
  have hmass (x : Space d) :
      (∫ y, kernel r s x y * (sqrtDensity ρ y)^2) = mix μ r s x := by
    calc
      (∫ y, kernel r s x y * (sqrtDensity ρ y)^2) =
          ∫ y, ρ y * kernel r s x y := by
            apply integral_congr_ae
            filter_upwards with y
            change kernel r s x y * (Real.sqrt (ρ y))^2 = _
            rw [Real.sq_sqrt (hρ.nonneg y)]
            ring
      _ = ∫ y, kernel r s x y ∂μ := (density_integral hρ _).symm
      _ = mix μ r s x := rfl
  let S (x : Space d) := ∫ y, kernel r s x y *
    (sqrtDensity ρ y * G y i)
  let B (x : Space d) := ∫ y, kernel r s x y * (G y i)^2
  have hid (x : Space d) : D i (mix μ r s) x = (2/r) * S x := by
    have he := weak_kernel_coordinate_identity hρ hs0 G hG hG₂ i x hr hs
    have he' : S x = (r/2) * D i (mix μ r s) x := by
      simpa [S, μ] using he
    rw [show D i (mix μ r s) x = D i (mix (densityMeasure ρ) r s) x by rfl, he']
    field_simp [hr.ne']
    rfl
  have hlog (x : Space d) :
      D i (logMix μ r s) x = ((2/r) * S x) / mix μ r s x := by
    change D i (fun y => Real.log (mix μ r s y)) x = _
    rw [D_log i (smooth_mix r μ hs) (fun z => (hmi z).ne') x, hid]
    field_simp [hr.ne', (hmi x).ne']
  have hcauchy (x : Space d) : S x ^ 2 ≤ mix μ r s x * B x := by
    have hc := kernel_cauchy hρ.sqrt_mem (hG₂ i) x r hs
    simpa only [S, B, hmass x] using hc
  have hpoint (x : Space d) :
      mix μ r s x * (D i (logMix μ r s) x)^2 ≤ (4/r^2) * B x := by
    rw [hlog x]
    have hmix : 0 < mix μ r s x := hmi x
    have hr2 : 0 < r^2 := sq_pos_of_pos hr
    have hden : 0 < r^2 * mix μ r s x := mul_pos hr2 hmix
    have halg : mix μ r s x * (((2/r)*S x)/(mix μ r s x))^2 =
        (4/r^2 * (S x)^2) / mix μ r s x := by
      field_simp [hr.ne', hmix.ne']
      ring
    rw [halg, div_le_iff₀ hmix]
    have hc := hcauchy x
    have hc' : (4/r^2) * (S x)^2 ≤ (4/r^2) * (mix μ r s x * B x) :=
      mul_le_mul_of_nonneg_left hc (by positivity)
    nlinarith [hc']
  have hmean := mean_kernel_square (hG₂ i) r hs
  have hR : Integrable (fun x => (4/r^2) * B x) := by
    dsimp [B]
    exact hmean.integrable.const_mul (4/r^2)
  have hL : Integrable
      (fun x => mix μ r s x * (D i (logMix μ r s) x)^2) := by
    refine hR.mono' ((smooth_mix r μ hs).continuous.mul
      ((smooth_D i (smooth_logMix μ r hs)).continuous.pow 2)).aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hmi x).le (sq_nonneg _))]
    exact hpoint x
  have henergy : info (logMix μ r s) i =
      ∫ x, mix μ r s x * (D i (logMix μ r s) x)^2 := by
    rw [info, energy_eq, law_integral (smooth_logMix μ r hs)]
    simp_rw [exp_logMix μ r hs]
  calc
    info (logMix μ r s) i =
        ∫ x, mix μ r s x * (D i (logMix μ r s) x)^2 := henergy
    _ ≤ ∫ x, (4/r^2) * B x := integral_mono_ae hL hR (ae_of_all _ hpoint)
    _ = (4/r^2) * ∫ x, G x i ^ 2 := by
      rw [integral_const_mul, (mean_kernel_square (hG₂ i) r hs).value]
    _ = 4 * (∫ x, G x i ^ 2) / r^2 := by ring

/-- The angular derivative of the averaged density is represented by the
angular derivative of the input root. -/
theorem weak_kernel_rotation_identity
    {ρ : Space d → ℝ} (hρ : Density ρ) (hs0 : Standard (densityMeasure ρ))
    (G : VectorField d) (hG : WeakGradient (sqrtDensity ρ) G)
    (hG₂ : ∀ c : Channel d, MemLp (fieldComponent G c) 2 volume)
    (i j : Fin d) (x : Space d) {r s : ℝ} (hs : 0 < s) :
    (∫ y, kernel r s x y *
      (sqrtDensity ρ y * fieldComponent G (.inr (i,j)) y)) =
        (1/2) * rot i j (mix (densityMeasure ρ) r s) x := by
  let μ := densityMeasure ρ
  have hprob : IsProbabilityMeasure μ := by dsimp [μ]; exact hs0.prob
  let : IsProbabilityMeasure μ := hprob
  let φ : Space d → ℝ := kernel r s x
  let Cφ : ℝ := (Real.sqrt (Real.pi*(2*s)))⁻¹ ^ d
  have hφ : ContDiff ℝ ∞ φ := smooth_kernel_right x r s
  have hCφ : 0 ≤ Cφ := by positivity
  have hφB (y : Space d) : |φ y| ≤ Cφ := by
    dsimp [φ,Cφ]
    rw [abs_of_pos (kernel_pos x y r hs)]
    exact gauss_bound _ hs
  obtain ⟨Ci,hCi,hDi⟩ := ((GaussTerm.normal (d := d) hs).partialD i).bounded
  obtain ⟨Cj,hCj,hDj⟩ := ((GaussTerm.normal (d := d) hs).partialD j).bounded
  have hDx_i (y : Space d) :
      |D i (fun z => kernel r s z y) x| ≤ Ci := by
    change |D i (fun z => gauss s (z-r • y)) x| ≤ Ci
    rw [D_translate i x (r • y) (smooth_gauss s)]
    simpa only [Real.norm_eq_abs] using hDi (x-r • y)
  have hDx_j (y : Space d) :
      |D j (fun z => kernel r s z y) x| ≤ Cj := by
    change |D j (fun z => gauss s (z-r • y)) x| ≤ Cj
    rw [D_translate j x (r • y) (smooth_gauss s)]
    simpa only [Real.norm_eq_abs] using hDj (x-r • y)
  let Crot : ℝ := |x i| * Cj + |x j| * Ci
  have hCrot : 0 ≤ Crot := by positivity
  have hrotB (y : Space d) : |rot i j φ y| ≤ Crot := by
    rw [show rot i j φ y = -rot i j (fun z => kernel r s z y) x by
      dsimp [φ]
      exact rot_kernel i j x y r s, abs_neg]
    unfold rot
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_mul]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (hDx_j y) (abs_nonneg (x i)))
      (mul_le_mul_of_nonneg_left (hDx_i y) (abs_nonneg (x j)))
  have hρφ' : Integrable (fun y => φ y * ρ y) := by
    apply hρ.integrable.bdd_mul hφ.continuous.aestronglyMeasurable (c := Cφ)
    exact ae_of_all _ fun y => by
      rw [Real.norm_eq_abs]
      exact hφB y
  have hρφ : Integrable (fun y => ρ y * φ y) :=
    hρφ'.congr (ae_of_all _ fun y => by ring)
  have hrotSmooth : ContDiff ℝ ∞ (fun y => rot i j φ y) := smooth_rot i j hφ
  have hρrot' : Integrable (fun y => rot i j φ y * ρ y) := by
    apply hρ.integrable.bdd_mul hrotSmooth.continuous.aestronglyMeasurable (c := Crot)
    exact ae_of_all _ fun y => by
      rw [Real.norm_eq_abs]
      exact hrotB y
  have hρrot : Integrable (fun y => ρ y * rot i j φ y) :=
    hρrot'.congr (ae_of_all _ fun y => by ring)
  let c : Channel d := .inr (i,j)
  have hpair : Integrable
      (fun y => sqrtDensity ρ y * fieldComponent G c y) :=
    hρ.sqrt_mem.integrable_mul (hG₂ c)
  have hterm' : Integrable
      (fun y => φ y * (sqrtDensity ρ y * fieldComponent G c y)) := by
    exact hpair.bdd_mul hφ.continuous.aestronglyMeasurable (c := Cφ)
      (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hφB y)
  have hterm : Integrable
      (fun y => 2 * sqrtDensity ρ y * fieldComponent G c y * φ y) :=
    (hterm'.const_mul 2).congr (ae_of_all _ fun y => by dsimp [c]; ring)
  have hcoords (k : Fin d) : MemLp (fun y => G y k) 2 volume := by
    exact hG₂ (.inl k)
  have hglobal := Density.global_parts hρ hG hcoords c φ hφ hρφ hρrot hterm
  have hrotMean : Mean μ (rot i j (mix μ r s) x)
      (fun y => rot i j (fun z => kernel r s z y) x) := by
    have hm := ((mean_D_kernel x μ r j hs).scale (x i)).sub
      ((mean_D_kernel x μ r i hs).scale (x j))
    simpa [rot] using hm.congr (fun y => rfl)
  have hdouble : (∫ y, 2 * sqrtDensity ρ y * fieldComponent G c y * φ y) =
      rot i j (mix μ r s) x := by
    calc
      (∫ y, 2 * sqrtDensity ρ y * fieldComponent G c y * φ y) =
          -∫ y, ρ y * rot i j φ y := hglobal
      _ = ∫ y, ρ y * rot i j (fun z => kernel r s z y) x := by
        rw [← integral_neg]
        apply integral_congr_ae
        filter_upwards with y
        change -(ρ y * rot i j φ y) = _
        rw [show rot i j φ y = -rot i j (fun z => kernel r s z y) x by
          dsimp [φ]
          exact rot_kernel i j x y r s]
        ring
      _ = ∫ y, rot i j (fun z => kernel r s z y) x ∂μ :=
        (density_integral hρ _).symm
      _ = rot i j (mix μ r s) x := hrotMean.value
  have hcomm : (∫ y, 2 * sqrtDensity ρ y * fieldComponent G c y * φ y) =
      2 * ∫ y, kernel r s x y * (sqrtDensity ρ y * fieldComponent G c y) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with y
    dsimp [φ]
    ring
  rw [hcomm] at hdouble
  nlinarith

/-- Gaussian convolution does not increase angular Fisher energy of a weak
square root. -/
theorem weak_rotation_energy_bound
    {ρ : Space d → ℝ} (hρ : Density ρ) (hs0 : Standard (densityMeasure ρ))
    (G : VectorField d) (hG : WeakGradient (sqrtDensity ρ) G)
    (hG₂ : ∀ c : Channel d, MemLp (fieldComponent G c) 2 volume)
    (i j : Fin d) {r s : ℝ} (hs : 0 < s) :
    energy (logMix (densityMeasure ρ) r s)
      (rot i j (logMix (densityMeasure ρ) r s)) ≤
        4 * (∫ x, fieldComponent G (.inr (i,j)) x ^ 2) := by
  let μ := densityMeasure ρ
  have hprob : IsProbabilityMeasure μ := by dsimp [μ]; exact hs0.prob
  let : IsProbabilityMeasure μ := hprob
  have hmi (z : Space d) : 0 < mix μ r s z := mix_pos z r μ hs
  let c : Channel d := .inr (i,j)
  let S (z : Space d) := ∫ y, kernel r s z y *
    (sqrtDensity ρ y * fieldComponent G c y)
  let B (z : Space d) := ∫ y, kernel r s z y * (fieldComponent G c y)^2
  have hmass (z : Space d) :
      (∫ y, kernel r s z y * (sqrtDensity ρ y)^2) = mix μ r s z := by
    calc
      (∫ y, kernel r s z y * (sqrtDensity ρ y)^2) =
          ∫ y, ρ y * kernel r s z y := by
            apply integral_congr_ae
            filter_upwards with y
            change kernel r s z y * (Real.sqrt (ρ y))^2 = _
            rw [Real.sq_sqrt (hρ.nonneg y)]
            ring
      _ = ∫ y, kernel r s z y ∂μ := (density_integral hρ _).symm
      _ = mix μ r s z := rfl
  have hrotMix (z : Space d) :
      rot i j (mix μ r s) z = 2 * S z := by
    have he := weak_kernel_rotation_identity hρ hs0 G hG hG₂ i j z (r := r) (s := s) hs
    have he' : S z = (1/2) * rot i j (mix μ r s) z := by
      simpa [S,c,μ] using he
    nlinarith [he']
  have hrotlog (z : Space d) :
      rot i j (logMix μ r s) z = (2*S z)/(mix μ r s z) := by
    have hdi : D i (logMix μ r s) z =
        (mix μ r s z)⁻¹ * D i (mix μ r s) z := by
      change D i (fun y => Real.log (mix μ r s y)) z = _
      exact D_log i (smooth_mix r μ hs) (fun y => (hmi y).ne') z
    have hdj : D j (logMix μ r s) z =
        (mix μ r s z)⁻¹ * D j (mix μ r s) z := by
      change D j (fun y => Real.log (mix μ r s y)) z = _
      exact D_log j (smooth_mix r μ hs) (fun y => (hmi y).ne') z
    calc
      rot i j (logMix μ r s) z =
          (mix μ r s z)⁻¹ * rot i j (mix μ r s) z := by
        unfold rot
        rw [hdi,hdj]
        ring
      _ = (mix μ r s z)⁻¹ * (2*S z) := by rw [hrotMix z]
      _ = (2*S z)/(mix μ r s z) := by ring
  have hcauchy (z : Space d) : S z ^ 2 ≤ mix μ r s z * B z := by
    have hc := kernel_cauchy hρ.sqrt_mem (hG₂ c) z r hs
    simpa only [S,B,c,hmass z] using hc
  have hpoint (z : Space d) :
      mix μ r s z * (rot i j (logMix μ r s) z)^2 ≤ 4 * B z := by
    rw [hrotlog z]
    have hm : 0 < mix μ r s z := hmi z
    have halg : mix μ r s z * ((2*S z)/(mix μ r s z))^2 =
        (4 * (S z)^2) / mix μ r s z := by
      field_simp [hm.ne']
      ring
    rw [halg, div_le_iff₀ hm]
    nlinarith [hcauchy z]
  have hmean := mean_kernel_square (hG₂ c) r hs
  have hR : Integrable (fun z => 4 * B z) := by
    dsimp [B]
    exact hmean.integrable.const_mul 4
  have hL : Integrable
      (fun z => mix μ r s z * (rot i j (logMix μ r s) z)^2) := by
    refine hR.mono' ((smooth_mix r μ hs).continuous.mul
      ((smooth_rot i j (smooth_logMix μ r hs)).continuous.pow 2)).aestronglyMeasurable ?_
    filter_upwards with z
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hmi z).le (sq_nonneg _))]
    exact hpoint z
  have henergy : energy (logMix μ r s) (rot i j (logMix μ r s)) =
      ∫ z, mix μ r s z * (rot i j (logMix μ r s) z)^2 := by
    rw [energy_eq, law_integral (smooth_logMix μ r hs)]
    simp_rw [exp_logMix μ r hs]
  calc
    energy (logMix μ r s) (rot i j (logMix μ r s)) =
        ∫ z, mix μ r s z * (rot i j (logMix μ r s) z)^2 := henergy
    _ ≤ ∫ z, 4 * B z := integral_mono_ae hL hR (ae_of_all _ hpoint)
    _ = 4 * ∫ z, fieldComponent G c z ^ 2 := by
      rw [integral_const_mul, (mean_kernel_square (hG₂ c) r hs).value]
    _ = 4 * ∫ x, fieldComponent G (.inr (i,j)) x ^ 2 := by rfl

/-- Both Gaussian channel estimates, packaged for the recovery argument. -/
theorem weak_channel_bounds
    {ρ : Space d → ℝ} (hρ : Density ρ) (hs0 : Standard (densityMeasure ρ))
    (G : VectorField d) (hG : WeakGradient (sqrtDensity ρ) G)
    (hG₂ : ∀ c : Channel d, MemLp (fieldComponent G c) 2 volume)
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    ChannelBounds ρ G r s := by
  have hcoord (i : Fin d) : MemLp (fun x => G x i) 2 volume := hG₂ (.inl i)
  apply channelBounds_of_parts
  · intro i
    exact weak_coordinate_fisher_bound hρ hs0 G hG hcoord i hr hs
  · intro i j
    exact weak_rotation_energy_bound hρ hs0 G hG hG₂ i j hs

end
end Landau.Dynamics
