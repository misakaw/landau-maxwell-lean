module
public import Sharp.Arc28Corners
public import Sharp.Arc28Gaussian
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Arc

open Landau.Dynamics Landau.Velocity.Atom

variable {p q x y l u v z c : ℝ}


open AngleMix TiltMixed PlaneHeat PlaneBlend

/-- Analytic obligations on each finite tree, independent of the cloud. -/
def FiniteCalculus : Prop :=
  ∀ y ∈ Ioc (0:ℝ) (3/5), ∀ N : ℕ, 0 < N → Differentiates N y ∧ IntegrableTerms N y

theorem terminal_parameter (ht : 0 < t) (hw : PlaneHeat.Window (scale t) z) :
    z / scale t ∈ Ioc (0:ℝ) (3/5) := by
  have hx := (scale_range ht).1
  exact ⟨div_pos ((by positivity : 0 < 5/4*(scale t)^3).trans hw.2.1) hx,
    (div_le_iff₀ hx).mpr (by nlinarith only [hw.2.2.1,sq_nonneg (scale t)])⟩

theorem approximation (hc : CornerLimit) (hf : FiniteCalculus) :
    ApproximationTest := by
  intro m _ A hs t ht j hw r hr b hb
  let y := diffusivity A.start j / scale t
  have hy : y ∈ Ioc (0:ℝ) (3/5) := terminal_parameter ht hw
  have hj : scale t*y = diffusivity A.start j := mul_div_cancel₀ _ (scale_range ht).1.ne'
  obtain ⟨i,hi⟩ := exists_ne j
  have hl := cloud_labels hs hi ht hj
  exact rectangle_approx (scale_range hr.1).1 hw.1 hy hb hl le_rfl
    (fun N hN => (hf y hy N hN).1) (fun N hN => (hf y hy N hN).2)
    analytic_integrals (hc.four hr hw.1 hy hi A b)

theorem planar_of_limits (hc : CornerLimit) (hf : FiniteCalculus) :
    Twin.bestConstant 2 = 3 :=
  TiltMixed.sufficient (approximation hc hf)

#print axioms approximation
#print axioms planar_of_limits

end Arc

end
end Landau.Sharp
