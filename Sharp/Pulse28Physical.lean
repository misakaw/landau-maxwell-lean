module
public import Sharp.Pulse28Compare
public import Sharp.Arc28Finite
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Pulse

open Landau.Dynamics Landau.Velocity.Atom AngleLaw28

variable {p z x y u δ τ R : ℝ} {k X : Space 2}

open Arc AngleMix

theorem physical_prob (hx : x ∈ Ioc (0:ℝ) (3/25)) (hy : y ∈ Icc (0:ℝ) (3/5))
    {N : ℕ} (hN : 0 < N) (Z : Space 2) :
    IsProbabilityMeasure (physicalMeasure N y x Z) := by
  have hd := (physical_bv hx hy hN Z).toDensity
  have hi : (∫ X, physicalDensity N y x Z X) = 1 := (physical_proper hx hy hN).integral _
  constructor
  rw [physicalMeasure,densityMeasure,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hd.integrable (ae_of_all _ hd.nonneg),hi,ENNReal.ofReal_one]

theorem physical_initial (δ : ℝ) (Z : Space 2) :
    PlaneTilt.kernel 0 δ Z 0 = Measure.dirac Z := by
  rw [PlaneTilt.kernel,System.curve_zero]

theorem root_time (t : ℝ) : -Real.log (rootQ (scale t)) = t := by
  rw [rootQ,scale,sub_sub_cancel,Real.log_sqrt (Real.exp_pos _).le,Real.log_exp]
  ring

def JointTest : Prop :=
  ∀ δ ∈ Ioo (0:ℝ) 1, ∀ Z : Space 2, ∀ T R,
    ContinuousOn (joined (PlaneTilt.kernel 0 δ Z) δ) (domain T R)

def TimeTest : Prop :=
  ∀ δ ∈ Ioo (0:ℝ) 1, ∀ Z : Space 2, ∀ T R, TimeEstimate (PlaneTilt.kernel 0 δ Z) δ T R

theorem physical_iteration (hj : JointTest) (ht : TimeTest)
    (hr : 0 < r) (hx : scale r < 3/25) (hy : y ∈ Ioc (0:ℝ) (3/5)) (Z k : Space 2) :
    Tendsto (fun N => arcFourierIter (rootQ (scale r)) (scale r*y) N Z N k) atTop
      (𝓝 (transform (PlaneTilt.kernel 0 (scale r*y) Z r) k)) := by
  have hs : scale r ∈ Ioc (0:ℝ) (3/25) := ⟨(scale_range hr).1,hx.le⟩
  have hd := parameter_product hs hy
  have hq := (root_range hs (Ioc_subset_Icc_self hy)).clock_domain
  have hu := iteration (physical_linear 0 hd Z).prob (physical_initial _ Z)
    hq (Ioo_subset_Icc_self hd) (hj _ hd Z _ _) (ht _ hd Z _ _)
    (k:=k) le_rfl
  rwa [root_time] at hu

#print axioms physical_prob
#print axioms physical_iteration

end Pulse

end
end Landau.Sharp
