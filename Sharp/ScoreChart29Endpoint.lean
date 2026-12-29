module
public import Sharp.ScoreChart29Criterion
public import Sharp.Trace29TailBound
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace ScoreChart
variable {d : ℕ}

open Landau.Sharp.Dual Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open Landau.Velocity.Walk
open ShadowLaw (unscale coldScale hotScale coldScale_pos hotScale_pos input)
open Tangent (side)
open scoped Matrix BigOperators NNReal
variable {q : ℕ} {k i : Fin (q+1)} {x v y : Space (q+1)}
  {z w : Space q} {a b c l s t : ℝ}
open Hinge (Fixed)
open FrameLaw (matrix fixed)
open Flex (Mat)
variable {A D : Mat (q+1)}
variable {J : Space q ≃L[ℝ] Space q} {S : ℝ} {m : ℝ≥0}
  {Ω : Type*} [MeasurableSpace Ω] (E : PinForm.Ensemble Ω q)
open Tangent (offset first last)
variable {σ : ℝ → ℝ → Measure ℝ} {g : Space q → ℝ} {u h : Space q} {R : ℝ}
open Tangent (normalize floorVar)
open ShadowLaw (observation)
variable {μ : Measure (FrameLaw.Frame k)} {ν : Measure (Space (q+1))}
open FrameLaw (law rotated)
open ScalarRisk (direction)
open Vista (Strip hotAt coldAt spreadAt rho deviation)
open ShadowLaw (initial finer)
open Dual.SplitHeat.BeamModel (beta)
variable {T δ r P Q : ℝ}

theorem regularity (hu : Strip (q+1) T δ r) (k : Fin (q+1)) (x : Space (q+1)) :
    Lyre.Light (finer k x T δ) ∧ Chime.Moments (finer k x T δ) := by
  have hd := hu.dim
  have hq : 0 < q := by omega
  have hl := (Hinge.relative_mem hu.time (Ioc_subset_Icc_self hu.range)).1
  exact ⟨Trace29Tail.observation_light hq hl,Trace29Tail.observation_moments hq hl⟩

theorem endpoint (he : PinForm.Centered E) (hu : Strip (q+1) T δ r)
    (h : ∀ μ : Measure (FrameLaw.Frame k), IsProbabilityMeasure μ → FrameLaw.Axes T μ →
      Estimates (spreadAt δ T k x) T μ (coldAt δ T k x)) :
    Beryl.Limit k x T δ := by
  obtain ⟨hl,hm⟩ := regularity hu k x
  exact of_prediction E hu hm hl (prediction E he hu hm h)

#print axioms regularity
#print axioms endpoint

end ScoreChart
end
end Landau.Sharp
