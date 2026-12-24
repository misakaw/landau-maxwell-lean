module

public import Landau.Supremum
public import Landau.SmoothedPDE
public import Landau.PreparedClosed
public import Landau.ClassicalTest
public import Landau.Adjoint

@[expose] public section

namespace Landau.Velocity
open MeasureTheory Set Filter Topology
open scoped ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000

variable {d : ℕ} {f g φ : Space d → ℝ} {i j : Fin d}

theorem spin_parts (hg : ContDiff ℝ ∞ g) (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport g) :
    (∫ x, g x * rot i j f x) = -∫ x, rot i j g x * f x := by
  have h1 := compact_parts j ((contDiff_apply ℝ (fun _ : Fin d => ℝ) i).mul hg)
    hf (hc.mul_left (f := fun x : Space d => x i))
  have h2 := compact_parts i ((contDiff_apply ℝ (fun _ : Fin d => ℝ) j).mul hg)
    hf (hc.mul_left (f := fun x : Space d => x j))
  have hrot : (fun x : Space d =>
      D j (fun y : Space d => y i * g y) x - D i (fun y : Space d => y j * g y) x) =
      rot i j g := by
    funext x
    simp (disch := fun_prop) only [D_mul, D_coord]
    unfold rot
    simp only [eq_comm]
    ring
  have hA : Integrable (fun x : Space d => D j (fun y => y i*g y) x*f x) :=
    ((smooth_D j ((contDiff_apply ℝ (fun _ : Fin d => ℝ) i).mul hg)).continuous.mul
      hf.continuous).integrable_of_hasCompactSupport
        ((hc.mul_left (f := fun x : Space d => x i)).fderiv_apply ℝ (e j) |>.mul_right)
  have hB : Integrable (fun x : Space d => D i (fun y => y j*g y) x*f x) :=
    ((smooth_D i ((contDiff_apply ℝ (fun _ : Fin d => ℝ) j).mul hg)).continuous.mul
      hf.continuous).integrable_of_hasCompactSupport
        ((hc.mul_left (f := fun x : Space d => x j)).fderiv_apply ℝ (e i) |>.mul_right)
  have hP : Integrable (fun x : Space d => g x * rot i j f x) :=
    (hg.continuous.mul (smooth_rot i j hf).continuous).integrable_of_hasCompactSupport
      (hc.mul_right (f' := rot i j f))
  have hQ : Integrable (fun x : Space d => (x i*g x)*D j f x) :=
    (((contDiff_apply ℝ (fun _ : Fin d => ℝ) i).mul hg).continuous.mul
      (smooth_D j hf).continuous).integrable_of_hasCompactSupport
        ((hc.mul_left (f := fun x : Space d => x i)).mul_right (f' := D j f))
  have hR : Integrable (fun x : Space d => (x j*g x)*D i f x) :=
    (((contDiff_apply ℝ (fun _ : Fin d => ℝ) j).mul hg).continuous.mul
      (smooth_D i hf).continuous).integrable_of_hasCompactSupport
        ((hc.mul_left (f := fun x : Space d => x j)).mul_right (f' := D i f))
  calc
    _ = (∫ x, (x i*g x)*D j f x) - ∫ x, (x j*g x)*D i f x := by
      rw [← integral_sub hQ hR]
      apply integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [rot]
      ring
    _ = -(∫ x, D j (fun y => y i*g y) x*f x) + ∫ x, D i (fun y => y j*g y) x*f x := by
      rw [h1, h2]
      ring
    _ = -∫ x, rot i j g x*f x := by
      rw [show -(∫ x, D j (fun y => y i*g y) x*f x) +
          ∫ x, D i (fun y => y j*g y) x*f x =
          -((∫ x, D j (fun y => y i*g y) x*f x) -
            ∫ x, D i (fun y => y j*g y) x*f x) by ring,
        ← integral_sub hA hB]
      congr 1
      exact integral_congr_ae (ae_of_all _ fun x => by
        change D j (fun y => y i*g y) x * f x -
          D i (fun y => y j*g y) x * f x = rot i j g x * f x
        rw [← congrFun hrot x]
        ring)

theorem X_parts (c : Channel d) (hg : ContDiff ℝ ∞ g) (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport g) :
    (∫ x, g x * X c f x) = -∫ x, X c g x * f x := by
  rcases c with i | ⟨i,j⟩
  · change (∫ x, g x * D i f x) = -∫ x, D i g x * f x
    exact compact_parts i hg hf hc
  · change (∫ x, g x * rot i j f x) = -∫ x, rot i j g x * f x
    exact spin_parts hg hf hc

theorem X_square_parts (c : Channel d) (hg : ContDiff ℝ ∞ g) (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport g) :
    (∫ x, g x * X c (X c f) x) = ∫ x, X c (X c g) x * f x := by
  have h₁ := X_parts c hg (smooth_X c hf) hc
  have h₂ := X_parts c (smooth_X c hg) hf (compact_X c hc)
  calc
    _ = -∫ x, X c g x * X c f x := h₁
    _ = -(-∫ x, X c (X c g) x * f x) := by rw [h₂]
    _ = _ := by ring

theorem laplace_parts (W : Channel d → ℝ) (hg : ContDiff ℝ ∞ g)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport g) :
    (∫ x, g x * laplace W f x) = ∫ x, f x * laplace W g x := by
  have hLeft (c : Channel d) : Integrable
      (fun x => g x * (W c * X c (X c f) x)) := by
    have hcont : Continuous (fun x => g x * (W c * X c (X c f) x)) :=
      hg.continuous.mul (continuous_const.mul (smooth_X c (smooth_X c hf)).continuous)
    exact hcont.integrable_of_hasCompactSupport
      (hc.mul_right (f' := fun x => W c * X c (X c f) x))
  have hRight (c : Channel d) : Integrable
      (fun x => f x * (W c * X c (X c g) x)) := by
    have hcont : Continuous (fun x => f x * (W c * X c (X c g) x)) :=
      hf.continuous.mul (continuous_const.mul (smooth_X c (smooth_X c hg)).continuous)
    have hcompact : HasCompactSupport (fun x => f x * (W c * X c (X c g) x)) := by
      have hh := (compact_X c (compact_X c hc)).mul_left (f := fun x => f x*W c)
      convert hh using 1
      funext x
      change f x * (W c * X c (X c g) x) =
        (f x * W c) * X c (X c g) x
      exact (mul_assoc _ _ _).symm
    exact hcont.integrable_of_hasCompactSupport
      hcompact
  calc
    _ = ∫ x, ∑ c, g x * (W c * X c (X c f) x) := by
      unfold laplace
      congr 1
      funext x
      rw [Finset.mul_sum]
    _ = ∑ c, ∫ x, g x * (W c * X c (X c f) x) :=
      integral_finsetSum _ (fun c _ => hLeft c)
    _ = ∑ c, W c * ∫ x, g x * X c (X c f) x := by
      apply Finset.sum_congr rfl
      intro c hc'
      calc
        _ = ∫ x, W c * (g x * X c (X c f) x) := by
          apply integral_congr_ae (ae_of_all _ fun x => by ring)
        _ = _ := integral_const_mul _ _
    _ = ∑ c, W c * ∫ x, X c (X c g) x * f x := by
      apply Finset.sum_congr rfl
      intro c hc'
      rw [X_square_parts c hg hf hc]
    _ = ∫ x, f x * laplace W g x := by
      symm
      calc
        _ = ∫ x, ∑ c, f x * (W c * X c (X c g) x) := by
          unfold laplace
          congr 1
          funext x
          rw [Finset.mul_sum]
        _ = ∑ c, ∫ x, f x * (W c * X c (X c g) x) :=
          integral_finsetSum _ (fun c _ => hRight c)
        _ = ∑ c, W c * ∫ x, X c (X c g) x * f x := by
          apply Finset.sum_congr rfl
          intro c hc'
          calc
            _ = ∫ x, W c * (X c (X c g) x * f x) := by
              apply integral_congr_ae (ae_of_all _ fun x => by ring)
            _ = _ := by rw [integral_const_mul]

theorem drift_parts (hg : ContDiff ℝ ∞ g) (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport g) :
    (∫ x, g x * (∑ i, D i (fun y => y i * f y) x)) =
      -∫ x, f x * euler g x := by
  have hLeft (i : Fin d) : Integrable
      (fun x => g x * D i (fun y => y i*f y) x) := by
    have hcont : Continuous (fun x => g x * D i (fun y => y i*f y) x) :=
      hg.continuous.mul (smooth_D i ((contDiff_apply ℝ (fun _ : Fin d => ℝ) i).mul hf)).continuous
    exact hcont.integrable_of_hasCompactSupport
      (hc.mul_right (f' := D i (fun y => y i*f y)))
  have hParts (i : Fin d) :=
    compact_parts i hg ((contDiff_apply ℝ (fun _ : Fin d => ℝ) i).mul hf) hc
  have hsumR (i : Fin d) : Integrable (fun x => f x*(x i*D i g x)) := by
    have hcont : Continuous (fun x => f x*(x i*D i g x)) :=
      hf.continuous.mul ((continuous_apply i).mul (smooth_D i hg).continuous)
    have hcompact : HasCompactSupport (fun x => f x*(x i*D i g x)) := by
      have hh := (hc.fderiv_apply ℝ (e i)).mul_left
        (f := fun x => f x*x i)
      convert hh using 1
      funext x
      change f x * (x i * D i g x) = (f x*x i) * D i g x
      ring
    exact hcont.integrable_of_hasCompactSupport hcompact
  have hsumL : (∫ x, g x * (∑ i, D i (fun y => y i*f y) x)) =
      ∑ i, ∫ x, g x * D i (fun y => y i*f y) x := by
    calc
      _ = ∫ x, ∑ i, g x * D i (fun y => y i*f y) x := by
        congr 1
        funext x
        rw [Finset.mul_sum]
      _ = _ := integral_finsetSum _ (fun i _ => hLeft i)
  have hsumRight : (∫ x, f x * euler g x) =
      ∑ i, ∫ x, f x*(x i*D i g x) := by
    calc
      _ = ∫ x, ∑ i, f x*(x i*D i g x) := by
        congr 1
        funext x
        simp only [euler, Finset.mul_sum]
      _ = _ := integral_finsetSum _ (fun i _ => hsumR i)
  calc
    _ = ∑ i, ∫ x, g x * D i (fun y => y i*f y) x := hsumL
    _ = -∑ i, ∫ x, D i g x * (x i*f x) := by
      calc
        _ = ∑ i, -(∫ x, D i g x * (x i*f x)) := by
          apply Finset.sum_congr rfl
          intro i hi
          exact hParts i
        _ = -∑ i, ∫ x, D i g x * (x i*f x) := by
          simp only [Finset.sum_neg_distrib]
    _ = -∑ i, ∫ x, f x * (x i*D i g x) := by
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      apply integral_congr_ae (ae_of_all _ fun x => by ring)
    _ = _ := by rw [hsumRight]

theorem generator_parts (M : Fin d → ℝ) (hg : ContDiff ℝ ∞ g)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport g) :
    (∫ x, g x * generator (weights M (order d)) f x) =
      ∫ x, f x * backward M g x := by
  have hgen := generator_decompose M (order d) hf
  have hL : Integrable (fun x => g x * laplace (weights M (order d)) f x) := by
    have hcont : Continuous (fun x => g x * laplace (weights M (order d)) f x) :=
      hg.continuous.mul (smooth_laplace _ hf).continuous
    exact hcont.integrable_of_hasCompactSupport
      (hc.mul_right (f' := laplace (weights M (order d)) f))
  have hD : Integrable (fun x => g x * (∑ i, D i (fun y => y i*f y) x)) := by
    have hcont : Continuous (fun x => g x * (∑ i, D i (fun y => y i*f y) x)) := by
      fun_prop
    exact hcont.integrable_of_hasCompactSupport
      (hc.mul_right (f' := fun x => ∑ i, D i (fun y => y i*f y) x))
  have hR1 : Integrable (fun x => f x*laplace (weights M (order d)) g x) := by
    have hcont : Continuous (fun x => f x*laplace (weights M (order d)) g x) :=
      hf.continuous.mul (smooth_laplace _ hg).continuous
    have hcompact : HasCompactSupport (fun x => f x*laplace (weights M (order d)) g x) := by
      exact (compact_laplace (weights M (order d)) hc).mul_left (f := f)
    exact hcont.integrable_of_hasCompactSupport hcompact
  have hR2 : Integrable (fun x => f x*euler g x) := by
    have hcont : Continuous (fun x => f x*euler g x) := hf.continuous.mul (smooth_euler hg).continuous
    have hcompact : HasCompactSupport (fun x => f x*euler g x) := by
      exact (euler_compact hc).mul_left (f := f)
    exact hcont.integrable_of_hasCompactSupport hcompact
  calc
    _ = ∫ x, g x * (laplace (weights M (order d)) f x +
        ∑ i, D i (fun y => y i*f y) x) := by rw [hgen]
    _ = (∫ x, g x * laplace (weights M (order d)) f x) +
        ∫ x, g x * (∑ i, D i (fun y => y i*f y) x) := by
      calc
        _ = ∫ x, g x * laplace (weights M (order d)) f x +
            g x * (∑ i, D i (fun y => y i*f y) x) := by
          congr 1
          funext x
          rw [mul_add]
        _ = _ := integral_add hL hD
    _ = (∫ x, f x * laplace (weights M (order d)) g x) -
        ∫ x, f x * euler g x := by
      rw [laplace_parts (weights M (order d)) hg hf hc,
        drift_parts hg hf hc]
      ring
    _ = ∫ x, f x * backward M g x := by
      unfold backward
      rw [← integral_sub hR1 hR2]
      congr 1
      funext x
      rw [mul_sub]

theorem joint_pair_continuous {U : Path d} (hU : Joint (Ici (0:ℝ)) U)
    (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    ContinuousOn (fun t => ∫ x, φ x * U t x) (Ici (0:ℝ)) := by
  let K := tsupport φ
  have hK : IsCompact K := hc
  have hcont : ContinuousOn (fun z : Phase d => φ z.2 * U z.1 z.2)
      (Ici (0:ℝ) ×ˢ (univ : Set (Space d))) := by
    exact (hφ.comp continuous_snd).continuousOn.mul hU.cont
  have hzero : ∀ t x, t ∈ Ici (0:ℝ) → x ∉ K → φ x * U t x = 0 := by
    intro t x ht hx
    have hφx : φ x = 0 := by
      by_contra hne
      exact hx (subset_tsupport _ (Function.mem_support.mpr hne))
    simp [hφx]
  exact continuousOn_integral_of_compact_support hK hcont hzero

theorem joint_pair_deriv {U V : Path d} (hU : Joint (Ici (0:ℝ)) U)
    (hV : Joint (Ici (0:ℝ)) V) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hder : ∀ x t, 0 < t → HasDerivAt (fun z => U z x) (V t x) t)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun z => ∫ x, φ x * U z x) (∫ x, φ x * V t x) t := by
  let K := tsupport φ
  have hK : IsCompact K := hc
  let s := Icc (t/2) (3*t/2)
  have hleft : t/2 < t := half_lt_self ht
  have hright : t < 3*t/2 := by linarith
  have hs : s ∈ 𝓝 t := Icc_mem_nhds hleft hright
  have hphase : ContinuousOn (fun z : Phase d => φ z.2 * V z.1 z.2)
      (Ici (0:ℝ) ×ˢ (univ : Set (Space d))) := by
    exact (hφ.continuous.comp continuous_snd).continuousOn.mul hV.cont
  have hboundSet : IsCompact (s ×ˢ K) := isCompact_Icc.prod hK
  have hphaseS : ContinuousOn (fun z : Phase d => φ z.2 * V z.1 z.2) (s ×ˢ K) :=
    hphase.mono (prod_mono (show s ⊆ Ici (0:ℝ) from fun u hu =>
      (half_pos ht).le.trans hu.1) (subset_univ K))
  obtain ⟨C₀, hC₀⟩ := hboundSet.exists_bound_of_continuousOn hphaseS
  let C := max C₀ 0
  have hC : 0 ≤ C := le_max_right _ _
  have hCbound : ∀ z ∈ s ×ˢ K, ‖φ z.2 * V z.1 z.2‖ ≤ C := by
    intro z hz
    exact (hC₀ z hz).trans (le_max_left _ _)
  have hsetMeas : MeasurableSet K := hK.isClosed.measurableSet
  have hFmeas : ∀ᶠ u in 𝓝 t,
      AEStronglyMeasurable (fun x => φ x * U u x) (volume.restrict K) := by
    filter_upwards [hs] with u hu
    have hu0 : 0 ≤ u := (half_pos ht).le.trans hu.1
    exact ((hφ.continuous.mul (hU.smooth u hu0).continuous).aestronglyMeasurable)
  have hFint : Integrable (fun x => φ x * U t x) (volume.restrict K) := by
    change IntegrableOn (fun x => φ x * U t x) K volume
    exact (hφ.continuous.mul (hU.smooth t ht.le).continuous).continuousOn.integrableOn_compact hK
  have hF'diff : ∀ᵐ x ∂volume.restrict K, ∀ u ∈ s,
      HasDerivAt (fun z => φ x * U z x) (φ x * V u x) u := by
    filter_upwards [ae_restrict_mem hsetMeas] with x hx
    intro u hu
    have hu0 : 0 < u := lt_of_lt_of_le (half_pos ht) hu.1
    simpa only [mul_comm (φ x) (V u x)] using (hder x u hu0).const_mul (φ x)
  have hF'derivMeas : AEStronglyMeasurable (fun x => φ x * V t x)
      (volume.restrict K) := by
    exact ((hφ.continuous.mul (hV.smooth t ht.le).continuous).aestronglyMeasurable)
  have hF'bound : ∀ᵐ x ∂volume.restrict K, ∀ u ∈ s,
      ‖φ x * V u x‖ ≤ C := by
    filter_upwards [ae_restrict_mem hsetMeas] with x hx
    intro u hu
    exact hCbound (u,x) ⟨hu,hx⟩
  have hCint : Integrable (fun _ : Space d => C) (volume.restrict K) := by
    change IntegrableOn (fun _ : Space d => C) K volume
    exact integrableOn_const hK.measure_lt_top.ne
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun u x => φ x * U u x) (F' := fun u x => φ x * V u x)
    (x₀ := t) (μ := volume.restrict K) hs hFmeas hFint hF'derivMeas hF'bound hCint hF'diff
  have hfull (u : ℝ) : (∫ x, φ x * U u x ∂volume.restrict K) =
      ∫ x, φ x * U u x := by
    calc
      _ = ∫ x in K, φ x * U u x := rfl
      _ = ∫ x, φ x * U u x := setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        have hφx : φ x = 0 := by
          by_contra hne
          exact hx (subset_tsupport _ (Function.mem_support.mpr hne))
        simp [hφx]
  have hfullV : (∫ x, φ x * V t x ∂volume.restrict K) = ∫ x, φ x * V t x := by
    calc
      _ = ∫ x in K, φ x * V t x := rfl
      _ = ∫ x, φ x * V t x := setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        have hφx : φ x = 0 := by
          by_contra hne
          exact hx (subset_tsupport _ (Function.mem_support.mpr hne))
        simp [hφx]
  convert hd.2 using 1
  · funext u
    exact (hfull u).symm
  · exact hfullV.symm

namespace MomentFlow
variable {ν : Curve d} {r s : ℝ} (h : MomentFlow ν) (hrs : Rescaling r s)
include h hrs

theorem smoothed_standard (t : ℝ) (ht : 0 ≤ t) :
    Standard (densityMeasure (flowDensity ν r s t)) := by
  have hn := NormalizedWeak.normal (MomentFlow.toNormalizedWeak h) t ht
  change Standard (densityMeasure (mix (ν t) r s))
  rw [hn.measure_mix r hrs.2.1]
  exact hn.mixed_standard r hrs

theorem smoothed_collision (φ : Space d → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (t : ℝ) (ht : 0 ≤ t) :
    collision (densityMeasure (flowDensity ν r s t)) φ =
      ∫ x, φ x * flowRhs ν r s t x := by
  let μ := densityMeasure (flowDensity ν r s t)
  have hn := NormalizedWeak.normal (MomentFlow.toNormalizedWeak h) t ht
  have hs : Standard μ := h.smoothed_standard hrs t ht
  have : IsProbabilityMeasure (ν t) := hn.prob
  have hm : Density (flowDensity ν r s t) := density_mix r hrs.2.1
  have hcoeff : diffusivity μ = flowCoeff ν r s t := by
    change diffusivity (densityMeasure (mix (ν t) r s)) = _
    exact hn.coeff_mix h.dim hrs
  have hgen := generator_parts (flowCoeff ν r s t) hφ
    (smooth_mix r (ν t) hrs.2.1) hc
  have hcoll := hs.collision_eq h.dim hφ (hs.collision_absolute hφ hc)
  calc
    collision μ φ = pairing μ (backward (diffusivity μ) φ) := hcoll
    _ = pairing μ (backward (flowCoeff ν r s t) φ) := by rw [hcoeff]
    _ = ∫ x, flowDensity ν r s t x * backward (flowCoeff ν r s t) φ x := by
      rw [pairing]
      exact hm.integral_formula _
    _ = ∫ x, φ x * flowRhs ν r s t x := by
      simpa [flowRhs, fieldWeights, flowDensity] using hgen.symm

omit h hrs in
theorem smoothDatum (h : MomentFlow ν) (hrs : Rescaling r s) :
    SmoothDatum (flowDensity ν r s) := by
  let f : ℝ → Space d → ℝ := flowDensity ν r s
  let hU : Joint (Ici (0:ℝ)) (fun t => f t) := h.joint_density r hrs.2.1
  let hV : Joint (Ici (0:ℝ)) (fun t => flowRhs ν r s t) := by
    have hc : ∀ c, ContinuousOn (fun t => fieldWeights (flowCoeff ν r s) t c)
        (Ici (0:ℝ)) := fun c => fieldWeights_cont
          (fun i => h.coeff_continuous (r := r) (s := s) i) c
    exact (hU.generator_cont hc).congr fun t ht x => rfl
  have hpDensity (t : ℝ) (ht : 0 ≤ t) : Density (f t) := by
    have : IsProbabilityMeasure (ν t) :=
      (NormalizedWeak.normal (MomentFlow.toNormalizedWeak h) t ht).prob
    change Density (mix (ν t) r s)
    exact density_mix r hrs.2.1
  have hpEq (φ : Space d → ℝ) (hφ : Continuous φ) (hc : HasCompactSupport φ)
      (t : ℝ) (ht : 0 ≤ t) :
      pairing (densityMeasure (f t)) φ = ∫ x, φ x * f t x := by
    rw [pairing, (hpDensity t ht).integral_formula]
    exact integral_congr_ae (ae_of_all _ fun x => by ring)
  have hpContinuous (φ : Space d → ℝ) (hφ : Continuous φ) (hc : HasCompactSupport φ) :
      ContinuousOn (fun t => pairing (densityMeasure (f t)) φ) (Ici (0:ℝ)) := by
    apply (joint_pair_continuous hU hφ hc).congr
    intro t ht
    exact hpEq φ hφ hc t ht
  have hpairDeriv (φ : Space d → ℝ) (hφ : ContDiff ℝ ∞ φ)
      (hc : HasCompactSupport φ) {t : ℝ} (ht : 0 < t) :
      HasDerivAt (fun z => pairing (densityMeasure (f z)) φ)
        (collision (densityMeasure (f t)) φ) t := by
    have hP := joint_pair_deriv hU hV hφ hc
      (fun x z hz => h.density_deriv x hrs hz) ht
    have hcoll := h.smoothed_collision hrs φ hφ hc t ht.le
    have hP' := hP.congr_deriv hcoll.symm
    refine hP'.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht] with z hz
    exact hpEq φ hφ.continuous hc z hz.le
  have hWeak : Weak (densityPath f) := by
    refine ⟨h.dim, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t ht
      exact (hpDensity t ht).finite
    · intro t ht
      exact (h.smoothed_standard hrs t ht).toSecondMoments
    · intro b hb
      refine ⟨(d:ℝ), ?_⟩
      intro t ht
      have hs := h.smoothed_standard hrs t ht.1
      have he : (∫ x, r2 x ∂densityMeasure (f t)) = (d:ℝ) :=
        hs.toSecondMoments.total.value.trans hs.trace
      change (∫ x, r2 x ∂densityMeasure (f t)) ≤ (d:ℝ)
      rw [he]
    · intro φ hφ hc
      exact hpContinuous φ hφ hc
    · intro φ hφ hc t ht
      exact (h.smoothed_standard hrs t ht).collision_absolute hφ hc
    · intro φ hφ hc
      apply TimeEquation.of_deriv
      · exact hpContinuous φ hφ.continuous hc
      · have hG := joint_pair_continuous hV hφ.continuous hc
        apply hG.congr
        intro t ht
        exact h.smoothed_collision hrs φ hφ hc t ht
      · intro t ht
        exact hpairDeriv φ hφ hc ht
  have hs0 := h.smoothed_standard hrs 0 le_rfl
  refine ⟨⟨hpDensity, hWeak, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hs0.mass_one]
    exact zero_lt_one
  · have : IsProbabilityMeasure (ν 0) :=
      (NormalizedWeak.normal (MomentFlow.toNormalizedWeak h) 0 le_rfl).prob
    exact smooth_mix r (ν 0) hrs.2.1
  · have : IsProbabilityMeasure (ν 0) :=
      (NormalizedWeak.normal (MomentFlow.toNormalizedWeak h) 0 le_rfl).prob
    intro x
    exact mix_pos x r (ν 0) hrs.2.1
  · simpa [initialMass, f] using hs0.mass_one
  · intro i
    exact hs0.centered i
  · exact hs0.toSecondMoments.total.value.trans hs0.trace

end MomentFlow

end
end Landau.Velocity


