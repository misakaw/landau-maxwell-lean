module
public import Landau.WalkLaw
public import Landau.Adjoint
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}


theorem tag_gauss_compact {φ : Space d → ℝ} (hc : HasCompactSupport φ)
    (y : Space d) {r : ℝ} (hr : r ≠ 0) :
    HasCompactSupport (fun z => φ (y+r • z)) :=
  hc.comp_homeomorph ((Homeomorph.smulOfNeZero r hr).trans (Homeomorph.addLeft y))

theorem tag_gauss_ibp (hb : 0 < b) {φ : Space d → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (y : Space d) (i : Fin d) :
    (∫ z : Space d, gauss 1 z * z i * φ (y+Real.sqrt b • z)) =
      Real.sqrt b * ∫ z : Space d, gauss 1 z * D i φ (y+Real.sqrt b • z) := by
  have hu : ContDiff ℝ ∞ (fun z => φ (y+Real.sqrt b • z)) := by fun_prop
  have hf := compact_parts i hu (smooth_gauss 1)
    (tag_gauss_compact hc y (Real.sqrt_pos.mpr hb).ne')
  have he : (∫ z : Space d, gauss 1 z * z i * φ (y+Real.sqrt b • z)) =
      -(∫ z : Space d, φ (y+Real.sqrt b • z)*D i (gauss 1) z) := by
    rw [← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    dsimp only
    rw [D_gauss]
    ring
  rw [he,hf,neg_neg,← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  dsimp only
  rw [D_affine i y z _ hφ]
  ring

theorem tag_gauss_parts (hb : 0 < b) {φ : Space d → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (y : Space d) (i : Fin d) :
    (∫ z : Space d, gauss 1 z * z i * D i φ (y+Real.sqrt b • z)) =
      Real.sqrt b * ∫ z : Space d, gauss 1 z * D i (D i φ) (y+Real.sqrt b • z) :=
  tag_gauss_ibp hb (smooth_D i hφ) (hc.fderiv_apply ℝ (e i)) y i

#print axioms tag_gauss_parts

end
end Landau.Sharp
