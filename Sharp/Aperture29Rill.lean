module
public import Sharp.Rill29Calibrate
public import Sharp.Rill29Frame
public import Sharp.Aperture29Frame
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000

namespace Aperture
open Rill
variable {d : ℕ} {l ξ : ℝ}

theorem rill_frame_cold_one (hd : 4 ≤ d) (hl : l ∈ Icc (0:ℝ) 1)
    (hξ : ξ ∈ Ioo (0:ℝ) 1) : (Rill.frame d l ξ 1).b = 1 := by
  simpa [Rill.frame] using (Rill.normal hd hl hξ)

theorem rill_frame_cold_derivative_zero (hd : 4 ≤ d) (hl : l ∈ Icc (0:ℝ) 1)
    (hξ : ξ ∈ Ioo (0:ℝ) 1) : (Rill.frame d l ξ 1).l = 0 := by
  have hconst : (fun t => Rill.cold d l t 1) =ᶠ[𝓝 ξ] fun _ => (1:ℝ) := by
    filter_upwards [Ioo_mem_nhds hξ.1 hξ.2] with t ht
    exact Rill.normal hd hl ht
  have hD := Rill.cold_dot (hd := hd) (hl := hl) (hξ := hξ)
    (hr := (by norm_num : (1:ℝ) ∈ Icc 0 1))
  have hC : HasDerivAt (fun _ : ℝ => (1:ℝ)) 0 ξ := hasDerivAt_const ξ 1
  have heq := hD.unique (hC.congr_of_eventuallyEq hconst)
  simpa [Rill.frame] using heq

theorem rill_precision_main_block {q : ℕ} {k : Fin (q+1)}
    (hd : 4 ≤ q+1) (hl : l ∈ Icc (0:ℝ) 1) (hξ : ξ ∈ Ioo (0:ℝ) 1)
    (x : Sill.State q) (T δ : ℝ)
    (hHot0 : LimitCost.intercept k T δ ξ k k -
      LimitCost.slope k T δ ξ k k * (Rill.frame (q+1) l ξ 1).m =
        1 / (Rill.frame (q+1) l ξ 1).m)
    (hHotC : LimitCost.slope k T δ ξ k k * (Rill.frame (q+1) l ξ 1).B *
      (Rill.frame (q+1) l ξ 1).N =
        (Rill.frame (q+1) l ξ 1).S * (Rill.frame (q+1) l ξ 1).N /
          (Rill.frame (q+1) l ξ 1).m)
    (hHC0 : ∀ i, LimitCost.intercept k T δ ξ k (k.succAbove i) = 0)
    (hHC1 : ∀ i, LimitCost.slope k T δ ξ k (k.succAbove i) *
      (Rill.frame (q+1) l ξ 1).N =
        (Rill.frame (q+1) l ξ 1).N / (Rill.frame (q+1) l ξ 1).m)
    (hCH0 : ∀ i, LimitCost.intercept k T δ ξ (k.succAbove i) k = 0)
    (hCH1 : ∀ i, LimitCost.slope k T δ ξ (k.succAbove i) k *
      (Rill.frame (q+1) l ξ 1).N =
        (Rill.frame (q+1) l ξ 1).N / (Rill.frame (q+1) l ξ 1).m)
    (hCC0 : ∀ i j, LimitCost.intercept k T δ ξ (k.succAbove i) (k.succAbove j) -
      LimitCost.slope k T δ ξ (k.succAbove i) (k.succAbove j) *
        Sill.diag i j = Sill.diag i j)
    (hCC1 : ∀ i j, LimitCost.slope k T δ ξ (k.succAbove i) (k.succAbove j) *
      (Rill.frame (q+1) l ξ 1).S * (Rill.frame (q+1) l ξ 1).N =
        (Rill.frame (q+1) l ξ 1).N * (Rill.frame (q+1) l ξ 1).B /
          (Rill.frame (q+1) l ξ 1).m) :
    Hinge.precision k T δ ξ ((Rill.frame (q+1) l ξ 1).main k 1 x) =
      SingleAxis.block k
        ((1 - (Rill.frame (q+1) l ξ 1).S * (Rill.frame (q+1) l ξ 1).N * Sill.tr x.C) /
          (Rill.frame (q+1) l ξ 1).m)
        (fun i => -((Rill.frame (q+1) l ξ 1).N / (Rill.frame (q+1) l ξ 1).m) * x.R i)
        (fun i j => Sill.diag i j +
          ((Rill.frame (q+1) l ξ 1).N * (Rill.frame (q+1) l ξ 1).B /
            (Rill.frame (q+1) l ξ 1).m) * x.C i j) := by
  have hb := rill_frame_cold_one (d:=q+1) hd hl hξ
  have hCC0' : ∀ i j,
      LimitCost.intercept k T δ ξ (k.succAbove i) (k.succAbove j) -
        LimitCost.slope k T δ ξ (k.succAbove i) (k.succAbove j) *
          (Rill.frame (q+1) l ξ 1).b * Sill.diag i j = Sill.diag i j := by
    intro i j
    rw [hb]
    simpa [one_mul] using hCC0 i j
  exact Aperture.precision_main_block (Rill.frame (q+1) l ξ 1) x T δ ξ
    hHot0 hHotC hHC0 hHC1 hCH0 hCH1 hCC0' hCC1

theorem rill_corrected_main_tangent_block {q : ℕ} {k : Fin (q+1)}
    (x : Sill.State q) (e a b : ℝ) :
    Hinge.corrected k a b ((Rill.frame (q+1) l ξ 1).main k e x)
        ((Rill.frame (q+1) l ξ 1).tangent k e x) =
      SingleAxis.block k
        ((Rill.frame (q+1) l ξ 1).top₁ e x -
          2*a*(Rill.frame (q+1) l ξ 1).top e x)
        (fun i => (Rill.frame (q+1) l ξ 1).side₁ x i -
          (a+b)*(Rill.frame (q+1) l ξ 1).side x i)
        (fun i j => (Rill.frame (q+1) l ξ 1).base₁ e x i j -
          2*b*(Rill.frame (q+1) l ξ 1).base e x i j) :=
  Aperture.corrected_main_tangent_block (Rill.frame (q+1) l ξ 1) x e a b

theorem rill_frame_speed_scale (hd : 4 ≤ d) (hl : l ∈ Icc (0:ℝ) 1)
    (hξ : ξ ∈ Ioo (0:ℝ) 1) :
    (Rill.frame d l ξ 1).B * Vista.chartUnit d (l*ξ) (Arch.time ξ)^2 =
      (Rill.frame d l ξ 1).S * Vista.cap d (l*ξ) (Arch.time ξ) := by
  let t := Arch.time ξ
  have ht : 0 < t := by dsimp [t]; exact Arch.time_pos hξ
  have hscale : scale t = ξ := by dsimp [t]; exact Arch.scale_time hξ.2
  have hdelta : l*ξ ∈ Icc (0:ℝ) (scale t) := by
    rw [hscale]
    constructor
    · exact mul_nonneg hl.1 hξ.1.le
    · nlinarith [mul_le_mul_of_nonneg_right hl.2 hξ.1.le]
  have hwidth : Intrinsic.width d ξ =
      Vista.clock (Dual.SplitHeat.BeamModel.beta d) t := by
    rfl
  have hcut := Arch.cutoff_clock hd t
  have hn := (Vista.norm_bounds hd ht hdelta).2.1
  have hdb : 0 < Vista.damp (1+Dual.SplitHeat.BeamModel.beta d) t :=
    Vista.damp_pos _ _
  have hdamp : (1-scale t)^2 =
      Vista.damp (1-Dual.SplitHeat.BeamModel.beta d) t *
        Vista.damp (1+Dual.SplitHeat.BeamModel.beta d) t := by
    calc
      (1-scale t)^2 = Vista.damp 1 t * Vista.damp 1 t := by
        rw [← Vista.damp_one]
        ring
      _ = Vista.damp (1+1) t := by rw [Vista.damp_add]
      _ = Vista.damp ((1-Dual.SplitHeat.BeamModel.beta d) +
          (1+Dual.SplitHeat.BeamModel.beta d)) t := by
        apply congrArg (fun a : ℝ => Vista.damp a t)
        ring
      _ = Vista.damp (1-Dual.SplitHeat.BeamModel.beta d) t *
          Vista.damp (1+Dual.SplitHeat.BeamModel.beta d) t :=
            (Vista.damp_add _ _ _).symm
  have hu : Vista.chartUnit d (l*ξ) t^2 =
      Vista.clock (Dual.SplitHeat.BeamModel.beta d) t *
        Vista.damp (1-Dual.SplitHeat.BeamModel.beta d) t *
        Vista.cap d (l*ξ) t := by
    rw [Vista.chartUnit, mul_pow, mul_pow, hdamp]
    calc
          Vista.damp (1-Dual.SplitHeat.BeamModel.beta d) t *
          Vista.damp (1+Dual.SplitHeat.BeamModel.beta d) t *
          Vista.normFactor d (l*ξ) t ^ 2 *
          Vista.clock (Dual.SplitHeat.BeamModel.beta d) t ^ 2 =
        Vista.damp (1-Dual.SplitHeat.BeamModel.beta d) t *
          Vista.clock (Dual.SplitHeat.BeamModel.beta d) t *
          (Vista.damp (1+Dual.SplitHeat.BeamModel.beta d) t *
            (Vista.normFactor d (l*ξ) t ^ 2 * Vista.clock (Dual.SplitHeat.BeamModel.beta d) t)) := by ring
      _ = Vista.damp (1-Dual.SplitHeat.BeamModel.beta d) t *
          Vista.clock (Dual.SplitHeat.BeamModel.beta d) t *
          (Vista.damp (1+Dual.SplitHeat.BeamModel.beta d) t *
            (Vista.cap d (l*ξ) t / Vista.damp (1+Dual.SplitHeat.BeamModel.beta d) t)) := by rw [hn]
      _ = Vista.clock (Dual.SplitHeat.BeamModel.beta d) t *
          Vista.damp (1-Dual.SplitHeat.BeamModel.beta d) t *
          Vista.cap d (l*ξ) t := by
        field_simp [hdb.ne']
  have hB : (Rill.frame d l ξ 1).B =
      (Vista.damp (1-Dual.SplitHeat.BeamModel.beta d) t)⁻¹ := by
    change (Arch.cutoff d (1*Intrinsic.width d ξ))⁻¹ = _
    rw [one_mul, hwidth, hcut]
  rw [show Arch.time ξ = t by rfl]
  rw [hB, show (Rill.frame d l ξ 1).S =
    Vista.clock (Dual.SplitHeat.BeamModel.beta d) t by rfl, hu]
  have hda : 0 < Vista.damp (1-Dual.SplitHeat.BeamModel.beta d) t := Vista.damp_pos _ _
  field_simp [hda.ne']

end Aperture
end
end Landau.Sharp
