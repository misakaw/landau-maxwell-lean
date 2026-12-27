module
public import Sharp.TagHeat27
public import Sharp.TagLinear
public import Sharp.ClockTag
public import Sharp.AxisPass
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}


open Landau.Velocity.Atom
variable [NeZero d] {δ : ℝ}

theorem tag_heat_eq (μ : Measure (Space d)) (δ : ℝ) (z : Space d) :
    tagHeatBranch μ δ z = tagSmoothed (tagResidualCurve μ δ z) (bandClock d δ) := by
  have h : tagResidualCurve μ δ z 0 = Measure.dirac z := Walk.System.curve_zero _ _
  funext t
  simp only [tagHeatBranch,tagSmoothed,h]

theorem tag_branch_linear (hd : 2 ≤ d) (hs : Standard μ)
    (hδ : MinDiffusion μ δ) {z : Space d}
    (he : branchDerivative (prescribed μ) (tagHeatBranch μ δ z)) :
    LinearLaw (prescribed μ) (tagHeatBranch μ δ z) := by
  rw [tag_heat_eq] at he ⊢
  have h : LinearLaw (tagResidual μ δ) (tagResidualCurve μ δ z) :=
    tagResidualSystem_linear_solution hs hd hδ.1 hδ.2.2 z
  exact tag_linear_of_deriv h (bandClock_contDiff d δ).continuous (bandClock_zero d δ)
    (fun _ ht => bandClock_pos_of_pos hd hδ.1 hδ.2.1 ht) (prescribed_cont μ) he

variable {ι : Type*} [Fintype ι] {A : Cloud ι d}

theorem tag_branch_identify (hd : 2 ≤ d) (hs : Standard A.start)
    (hδ : MinDiffusion A.start δ)
    (he : ∀ k, branchDerivative (prescribed A.start) (tagHeatBranch A.start δ (A.z k)))
    (ht : 0 < t) (k : ι) :
    tagFlow A k t =
      law (logMix (tagResidualCurve A.start δ (A.z k) t) 1 (bandClock d δ t)) := by
  have hg : A.Branches (fun j => tagHeatBranch A.start δ (A.z j)) :=
    fun j => ⟨tag_branch_linear hd hs hδ (he j), tagHeatBranch_zero _ _ _⟩
  exact ((Cloud.tagged_branches hs hd zero_lt_one).tagged hg hs hd k ht.le).trans
    (tagHeatBranch_positive _ _ _ ht)

#print axioms tag_branch_linear
#print axioms tag_branch_identify

end
end Landau.Sharp
