module
public import Sharp.TagHeatCart27
public import Sharp.TagHeatSpin27
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}


open Landau.Angular
variable {φ : Space d → ℝ}

theorem tag_shifted_backward (hφ : ContDiff ℝ ∞ φ) (y M z : Space d) (b : ℝ) :
    backward M (fun u => φ (u+Real.sqrt b • z)) y =
      backward (fun i => M i+b) φ (y+Real.sqrt b • z) +
      (∑ i, tagCartError φ y b i z) -
      (1/order d) * half (fun i j => tagRotError φ y (Real.sqrt b) i j z) := by
  have hs : half (fun i j => rot i j (rot i j (fun u => φ (u+Real.sqrt b • z))) y) =
      half (fun i j => rot i j (rot i j φ) (y+Real.sqrt b • z)) -
      half (fun i j => tagRotError φ y (Real.sqrt b) i j z) := by
    simp only [half,← tag_rot_error hφ,Finset.sum_sub_distrib]
    ring
  unfold backward
  rw [laplace_weights,laplace_weights,hs]
  simp only [tag_D_shift hφ,fun i => tag_D_shift (smooth_D i hφ),tagCartError,
    euler,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  ring

theorem tag_heat_rotate_mean (hb : 0 < b) (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (y M : Space d) :
    Mean volume (∫ z : Space d, gauss 1 z * backward (fun i => M i+b) φ (y+Real.sqrt b • z))
      (fun z : Space d => gauss 1 z * backward M (fun u => φ (u+Real.sqrt b • z)) y) := by
  have hr := (Real.sqrt_pos.mpr hb).ne'
  have hf : Continuous (fun z => backward (fun i => M i+b) φ (y+Real.sqrt b • z)) :=
    (smooth_backward _ hφ).continuous.comp (by fun_prop)
  have hh := mean_gaussPair 1 hf (tag_gauss_compact (compact_backward _ hc) y hr)
  have ht := Mean.univ fun i => tag_mean_cart_error hb hφ hc y i
  have hs := Mean.univ fun i => Mean.univ fun j =>
    tag_mean_rot_error hr hφ hc y i j
  have he := (hh.add ht).sub ((hs.div 2).scale (1/order d))
  simp only [Finset.sum_const_zero,zero_div,mul_zero,add_zero,sub_zero] at he
  refine he.congr fun z => ?_
  rw [tag_shifted_backward hφ]
  simp only [half,← Finset.mul_sum]
  ring

theorem tag_heat_rotate (hb : 0 < b) (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (y M : Space d) :
    (∫ z : Space d, gauss 1 z * backward M (fun u => φ (u+Real.sqrt b • z)) y) =
    ∫ z : Space d, gauss 1 z * backward (fun i => M i+b) φ (y+Real.sqrt b • z) :=
  (tag_heat_rotate_mean hb hφ hc y M).value

#print axioms tag_heat_rotate

end
end Landau.Sharp
