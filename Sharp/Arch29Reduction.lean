module
public import Sharp.Arch29Limits
public import Sharp.Rim29Reduction
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Arch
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
open Branch Stage Roll
open Rim (Orth orbit later)
open Trace29 (pathHeatStep pathDriftStep rotatedFamily physicalStepVariance)
variable {m : Mesh d T} {w : m.Words}
open Vista (bill mass travelTime)
variable {ι : Type*} [Fintype ι] {J : Cloud ι d} {M : Space d} {ε η : ℝ}
open Landau.Paper Landau.Paper.TwoBeamAudit
variable [NeZero d]

theorem Tests.payment (h : Tests J k T v) (hs : Standard J.start)
    (hu : Strip d T (diffusivity J.start k) v) :
    Hot.payment J k T ≤ Flame.envelope (scale T) v :=
  Rim.payment hs hu (h.middle hs hu)

/-- The only estimates requested here concern the concrete normalized
finite Gaussian paths. -/
theorem of_tests (hd : 4 ≤ d)
    (h : ∀ m : ℕ, m ≤ d+d*(d+1)/2+1 → ∀ J : Cloud (Fin m) d, Standard J.start →
      ∀ k : Fin d, MinDiffusion J.start (diffusivity J.start k) →
        ∀ T v, Strip d T (diffusivity J.start k) v → Tests J k T v) :
    allTimes d = (d:ℝ≥0∞)+1 :=
  Rim.of_centered hd fun m hm J hs k hk T v hu =>
    (h m hm J hs k hk T v hu).middle hs hu

theorem of_endpoints (hd : 4 ≤ d)
    (ha : ∀ m : ℕ, m ≤ d+d*(d+1)/2+1 → ∀ J : Cloud (Fin m) d, Standard J.start →
      ∀ k : Fin d, MinDiffusion J.start (diffusivity J.start k) →
        ∀ T v, Strip d T (diffusivity J.start k) v → AtZero J k T v)
    (hr : ∀ m : ℕ, m ≤ d+d*(d+1)/2+1 → ∀ J : Cloud (Fin m) d, Standard J.start →
      ∀ k : Fin d, MinDiffusion J.start (diffusivity J.start k) →
        ∀ T v, Strip d T (diffusivity J.start k) v →
          ∃ M : Space d, 0 ≤ M k ∧ AtPositive J k T M) :
    allTimes d = (d:ℝ≥0∞)+1 := by
  refine of_tests hd fun m hm J hs k hk T v hu => ?_
  obtain ⟨M, hM, hr'⟩ := hr m hm J hs k hk T v hu
  exact of_limits (ha m hm J hs k hk T v hu) hr' hu.time hM

#print axioms Tests.payment
#print axioms of_tests
#print axioms of_endpoints

end Arch
end
end Landau.Sharp
