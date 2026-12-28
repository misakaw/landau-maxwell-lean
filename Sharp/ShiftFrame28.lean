module
public import Sharp.TagHeat27
public import Sharp.ClockedFlow
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Shift

open Landau.Dynamics Landau.Velocity.Atom

/-- The response to the initial point is affine for each common record. -/
theorem residual_affine (μ : Measure (Space d)) : (tagResidualSystem μ 0).Affine := by
  constructor
  · intro x y c
    change (-2:ℝ) • (x+c • y) - (-2:ℝ) • x = c • ((-2:ℝ) • y - (-2:ℝ) • (0:Space d))
    module
  · rintro (i|⟨i,j⟩) t x y c
    · simp [tagResidualSystem,maxwellSystem,maxwellNoise]
    · ext k
      simp only [tagResidualSystem,maxwellSystem,maxwellNoise,spinVec,Pi.smul_apply,Pi.add_apply,
        Pi.sub_apply,Pi.zero_apply,smul_eq_mul]
      ring

variable [NeZero d] (E : Experiment d) (μ : Measure (Space d)) (t : ℝ)

def source (x : Space d) (w : Records d) :=
  E.flow (residual_affine μ) t (w,x)

def disturbance (v : Space d) (w : Records d) :=
  source E μ t v w - source E μ t 0 w - v

theorem source_meas (x : Space d) : Measurable (source E μ t x) :=
  (E.flow_meas _ _).comp (measurable_id.prodMk measurable_const)

theorem disturbance_meas (v : Space d) : Measurable (disturbance E μ t v) :=
  ((source_meas E μ t v).sub (source_meas E μ t 0)).sub measurable_const

theorem source_aff (x v : Space d) (w : Records d) (s : ℝ) :
    source E μ t (x+s • v) w - s • v =
      source E μ t x w + s • disturbance E μ t v w := by
  have h : source E μ t (x+s • v) w - source E μ t x w =
      s • (source E μ t v w - source E μ t 0 w) :=
    E.flow_affine (residual_affine μ) t w x v s
  unfold disturbance
  rw [smul_sub,← h]
  abel

theorem source_preserving (ht : 0 ≤ t) (x : Space d) :
    MeasurePreserving (source E μ t x) E.P (tagResidualCurve μ 0 x t) := by
  refine ⟨source_meas E μ t x,?_⟩
  have h := E.flow_law (residual_affine μ) (dirac_second x) ht
  rw [Measure.prod_dirac,Measure.map_map (E.flow_meas _ _) (by fun_prop)] at h
  exact h

#print axioms source_preserving
#print axioms source_aff

end Shift

end
end Landau.Sharp
