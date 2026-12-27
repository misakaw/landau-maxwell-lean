module
public import Sharp.TagHeatIBP27
public import Landau.GaussianBackward
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}


variable {φ : Space d → ℝ}

def tagCartError (φ : Space d → ℝ) (y : Space d) (b : ℝ) (i : Fin d)
    (z : Space d) :=
  Real.sqrt b * z i * D i φ (y+Real.sqrt b • z) -
    b * D i (D i φ) (y+Real.sqrt b • z)

theorem tag_mean_cart_error (hb : 0 < b) (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (y : Space d) (i : Fin d) :
    Mean volume 0 (fun z => gauss 1 z * tagCartError φ y b i z) := by
  have hr := (Real.sqrt_pos.mpr hb).ne'
  have hk : HasCompactSupport (D i φ) := hc.fderiv_apply ℝ (e i)
  have hK : HasCompactSupport (D i (D i φ)) := hk.fderiv_apply ℝ (e i)
  let G := fun z => D i φ (y+Real.sqrt b • z)
  let H := fun z => D i (D i φ) (y+Real.sqrt b • z)
  have hg : Continuous G := (smooth_D i hφ).continuous.comp (by fun_prop)
  have hh : Continuous H := (smooth_D i (smooth_D i hφ)).continuous.comp (by fun_prop)
  have hi : Mean volume (Real.sqrt b * gaussPair 1 H)
      (fun z => gauss 1 z * z i * G z) :=
    ⟨(((smooth_gauss 1).continuous.mul (continuous_apply i)).mul hg).integrable_of_hasCompactSupport
      ((tag_gauss_compact hk y hr).mul_left),tag_gauss_parts hb hφ hc y i⟩
  have hj := mean_gaussPair 1 hh (tag_gauss_compact hK y hr)
  refine (((hi.scale (Real.sqrt b)).sub (hj.scale b)).change_value ?_).congr ?_
  · rw [← mul_assoc,Real.mul_self_sqrt hb.le,sub_self]
  intro z
  unfold G H tagCartError
  ring

#print axioms tag_mean_cart_error

end
end Landau.Sharp
