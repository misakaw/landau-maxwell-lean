module
public import Landau.MaxwellDiffusion
public import Landau.WellPosed
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}


/-- All terminal times are run on a single unit interval.  The same
record is used at every horizon. -/
def clockSystem (μ : Measure (Space d)) (a : ℝ) : Walk.System d where
  drift x := a • (physical μ).drift x
  noise i r x := Real.sqrt a • (physical μ).noise i (a*r) x
  drift_smooth := by
    have h : ContDiff ℝ ∞ (fun _ : Space d => a) := contDiff_const
    exact h.smul (physical μ).drift_smooth
  noise_smooth := by
    intro i r
    have h : ContDiff ℝ ∞ (fun _ : Space d => Real.sqrt a) := contDiff_const
    exact h.smul ((physical μ).noise_smooth i (a*r))
  joint := by
    intro i
    have h : Continuous (fun z : Phase d => (a*z.1,z.2)) := by fun_prop
    exact (continuous_const (y := Real.sqrt a)).smul (((physical μ).joint i).comp h)

theorem clock_affine (μ : Measure (Space d)) (a : ℝ) : (clockSystem μ a).Affine := by
  constructor
  · intro x y c
    simp only [clockSystem,← smul_sub,(physical_affine μ).drift x y c]
    exact smul_comm _ _ _
  · intro i r x y c
    simp only [clockSystem,← smul_sub,(physical_affine μ).noise i (a*r) x y c]
    exact smul_comm _ _ _

theorem clock_step (μ : Measure (Space d)) (ha : 0 ≤ a) (r : ℝ) :
    (clockSystem μ a).step r = (physical μ).step (a*r) := by
  funext k i x
  have he : (k:ℝ)*(a*r) = a*(k*r) := by ring
  simp only [Walk.System.step,Walk.System.jump,clockSystem,he,move,smul_smul,
    Real.sqrt_mul ha,mul_comm r a,mul_comm (Real.sqrt r) (Real.sqrt a)]

variable [NeZero d]

def clockPosition (E : Experiment d) (μ : Measure (Space d)) (a : ℝ) : World d → Space d :=
  E.flow (clock_affine μ a) 1

theorem clock_meas (E : Experiment d) (μ : Measure (Space d)) (a : ℝ) :
    Measurable (clockPosition E μ a) := E.flow_meas _ _

/-- Exact marginal of the common-clock realization, including singular input
laws. The equality follows already at each discrete step. -/
theorem clock_law (E : Experiment d) (hv : MomentFlow ν) (he : ν 0 = μ)
    (ha : 0 < a) : MeasurePreserving (clockPosition E μ a) (E.P.prod μ) (ν a) := by
  have hs : Standard μ := he ▸ hv.normal 0 le_rfl
  have := hs.prob
  refine ⟨clock_meas _ _ _, ?_⟩
  rw [clockPosition,E.flow_law _ hs.toSecondMoments zero_le_one,
    hv.unique (Walk.solution hs hv.dim ha) (he.trans (evolution_zero a).symm) ha.le]
  have hj : (clockSystem μ a).gridLaw μ 1 1 = (physical μ).gridLaw μ a a := by
    funext n
    apply ProbabilityMeasure.toMeasure_injective
    change (clockSystem μ a).law μ (mesh 1 n) (grid (mesh 1 n) 1) =
      (physical μ).law μ (mesh a n) (grid (mesh a n) a)
    rw [grid_end zero_lt_one,grid_end ha,Walk.System.law,Walk.System.law,clock_step μ ha.le]
    simp [mesh]
  change (clockSystem μ a).curve μ 1 1 = (physical μ).curve μ a a
  rw [Walk.System.curve,Walk.System.curve,hj]

#print axioms clock_law

end
end Landau.Sharp
