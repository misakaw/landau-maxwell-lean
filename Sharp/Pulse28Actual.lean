module
public import Sharp.Pulse28Levy
public import Sharp.AngleLaw28UI
public import Sharp.ScoreLaw28Mixture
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

open Arc

theorem tree_formula : TreeFormula :=
  fun _ hx _ hy _ hn Z k => ScoreLaw28Mixture.physicalMeasure_coordinateCharFun hx hy hn Z k

theorem joint_test : JointTest := by
  intro δ hd Z T R
  obtain ⟨hs,he,_⟩ := PlaneTilt.example_correct 0 hd
  rw [← PlaneTilt.kernel_identity hs he Z]
  exact tagLaw_parametric_complex_pairing_continuous _ Z hs _
    (compact_domain T R) (fun p : Params => p.2.1) (by fun_prop) (fun _ hp => hp.2.1.1)
    (test δ) (cont_test δ) _ (test_bound (Ioo_subset_Icc_self hd) T R)

theorem kernel_limit (ht : TimeTest) : WeakLimit :=
  limit_of_tests joint_test ht tree_formula

#print axioms tree_formula
#print axioms joint_test
#print axioms kernel_limit

end Pulse

end
end Landau.Sharp
