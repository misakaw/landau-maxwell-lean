module
public import Sharp.LinearUnique28
public import Sharp.TagBranchSolution28
public import Sharp.MovingProject28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace CommonLinear

open Landau.Dynamics Landau.Velocity.Atom

variable {M : ℝ → Fin d → ℝ} {x : Space d} {f : Space d → ℝ} {C : ℝ}
    {ξ : Curve d}

variable [NeZero d] {δ : ℝ}

theorem prescribed_law (hd : 2 ≤ d) (hμ : Standard μ) {η : Measure (Space d)}
    [IsProbabilityMeasure η] (hη : SecondMoments η) (hh : 0 < h) :
    LinearLaw (prescribed μ) ((Walk.physical μ).curve η h) :=
  (physical_affine μ).controlled.linearLaw hη hh hd
    (fun _ ht _ hφ => maxwell_op hd _ (hμ.prescribed_allowed hd ht) hφ)

theorem mesh_independent (hd : 2 ≤ d) (hμ : Standard μ) {η : Measure (Space d)}
    [IsProbabilityMeasure η] (hη : SecondMoments η) (ha : 0 < a) (hb : 0 < b) (ht : 0 ≤ t) :
    (Walk.physical μ).curve η a t = (Walk.physical μ).curve η b t :=
  prescribed_unique hμ (prescribed_law hd hμ hη ha) (prescribed_law hd hμ hη hb)
    (by rw [System.curve_zero,System.curve_zero]) ht

/-- In particular, a point used for differentiation need not have
positive mass, or belong to the support of the prescribed initial law. -/
theorem heat (hd : 2 ≤ d) (hμ : Standard μ) (hδ : MinDiffusion μ δ)
    (z : Space d) (hh : 0 < h) (ht : 0 < t) :
    tagLaw μ z h t = law (logMix (tagResidualCurve μ δ z t) 1 (bandClock d δ t)) := by
  refine Eq.trans ?_ (tagHeatBranch_positive μ δ z ht)
  exact prescribed_unique hμ (prescribed_law hd hμ (dirac_second z) hh)
    (tag_heat_linear hd hμ hδ z)
    (by rw [tagLaw,System.curve_zero,tagHeatBranch_zero]) ht.le

theorem projection (hd : 2 ≤ d) (hμ : Standard μ) (j : Fin d) (ht : 0 < t) (v : Space d) :
    (terminal (Moving.system j t v (Moving.data j t μ))).map
      (fromAtom (Moving.frame j) (Moving.start j t v) t) =
        tagLaw μ (Moving.start j t v) 1 t :=
  (Moving.terminal_eq hd j ht μ v).trans
    (mesh_independent hd hμ (dirac_second _) ht zero_lt_one ht.le)

#print axioms heat
#print axioms projection

end CommonLinear

end
end Landau.Sharp
