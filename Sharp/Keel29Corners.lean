module
public import Sharp.Keel29Weights
public import Sharp.Keel29Majorant
public import Sharp.Arch29Reduction
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Keel
variable {d : ℕ}

open Landau.Sharp.Dual Dual.SplitHeat Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open Landau.Velocity.Walk
open March (Grid)
open BeamModel (beta)
open Vista (clock damp cap normFactor chartUnit price Strip)
variable {T t r s u v ξ δ : ℝ} {i : ℕ} {g : Grid T}
open Flex (Mat)
open Sway (Track changeCov changeVec)
open scoped Matrix MatrixOrder
variable {x z L : Space d} {k : Fin d} {Q : Mat d}
open Branch (Mesh)
open Rim (Orth orbit later)
open Trace29 (pathHeatStep pathDriftStep rotatedFamily physicalStepVariance)
variable {m : Mesh d T} {w : m.Words}
open Arch (amount time start output point spread subtract scaleAt)
variable {ι : Type*} [Fintype ι] {J : Cloud ι d} {M : Space d} {ε η : ℝ}
open scoped BigOperators
variable {μ : Measure (Space d)} {D : Space d} {P : Fin d → ℝ}
open Landau.Paper Landau.Paper.TwoBeamAudit

theorem Target.combine (hd : 2 ≤ d) (hs : Standard μ) (hδ : 0 < diffusivity μ k)
    (ht : ∀ b, b ≠ k → Target k T (diffusivity μ k) M (vertex k (diffusivity μ k) b)) :
    Target k T (diffusivity μ k) M (Velocity.diagonal μ) := by
  intro G hg u ξ hv hx hc ε he
  have hu (b : Fin d) : ∀ᶠ n in atTop, b ≠ k →
      bound k (G n) (diffusivity μ k) (u n) M (vertex k (diffusivity μ k) b) ≤ 5/4+ε := by
    by_cases hb : b=k
    · exact Eventually.of_forall fun n h => (h hb).elim
    exact (ht b hb G hg u ξ hv hx hc ε he).mono fun _ h _ => h
  filter_upwards [eventually_all.mpr hu] with n hn
  exact total_le hd hs hδ (skeleton d (G n)) (u n) M _ hn

def Corners (k : Fin d) (T δ : ℝ) : Prop :=
  ∃ M : Space d, 0 ≤ M k ∧ ∀ b, b ≠ k → Target k T δ M (vertex k δ b)

theorem Corners.positive (hs : Standard J.start)
    (hu : Strip d T (diffusivity J.start k) v)
    (h : Corners k T (diffusivity J.start k)) :
    ∃ M : Space d, 0 ≤ M k ∧ Arch.AtPositive J k T M := by
  obtain ⟨M,hm,ht⟩ := h
  have hd : 2 ≤ d := by have := hu.dim; omega
  exact ⟨M,hm, Target.positive hs hu (Target.combine hd hs hu.range.1 ht)⟩

/-- The positive-parameter estimate now has no input cloud. The zero
endpoint retains all the original labels, weights and signed motion. -/
theorem of_corners [NeZero d] (hd : 4 ≤ d)
    (ha : ∀ m : ℕ, m ≤ d+d*(d+1)/2+1 → ∀ J : Cloud (Fin m) d, Standard J.start →
      ∀ k : Fin d, MinDiffusion J.start (diffusivity J.start k) →
        ∀ T v, Strip d T (diffusivity J.start k) v → Arch.AtZero J k T v)
    (hr : ∀ k : Fin d, ∀ T δ v, Strip d T δ v → Corners k T δ) :
    allTimes d = (d:ℝ≥0∞)+1 :=
  Arch.of_endpoints hd ha fun _ _ _ hs k _ T v hu =>
    Corners.positive hs hu (hr k T _ v hu)

#print axioms Target.combine
#print axioms of_corners

end Keel
end
end Landau.Sharp
