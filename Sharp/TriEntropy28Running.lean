module
public import Sharp.TriEntropy28Frame
public import Sharp.TriEntropy28Direct
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped Matrix ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 4096

namespace TriEntropy
open TriBayes TriGauss AngleMix

variable {n : ℕ} {w : Fin n → ℝ}

open Landau.Dynamics Landau.Velocity.Atom Landau.Velocity.Walk
open Landau.Angular Landau.Sharp.Dual Landau.Sharp.Dual.Prompt
open TriMoment TriMoment.Rotation
variable {ι : Type} [Fintype ι] {A : Cloud ι 3} {μ : Measure (Space 3)}
variable {s t l δ η : ℝ}

variable {p : ι → ℝ} {v : ι → Tag} {u ε : ℝ}

open TriMoment.Angular (angle)
variable {N : ℕ} {z q Q : ℝ}

variable {U : ℝ → Rotation.Phase N} {D : Rotation.Phase N}

def testRate (q : ℝ) (w : Tag) (F D : Rotation.Phase N) :=
  liftHot (fun i => hotRateValue q w F D i - chartDrift 0 * vect q w F i 0)

theorem uncorrected_test (q : ℝ) (w : Tag) (F D : Rotation.Phase N) (i : Draw N) :
    boostVec chartDrift (hotOnly (vect q w F) i) (testRate q w F D i) =
      ![hotRateValue q w F D i,0,0] := by
  funext j
  fin_cases j <;> simp [boostVec,testRate,hotOnly,liftHot]

theorem split_rate (q : ℝ) (w : Tag) (F D : Rotation.Phase N) :
    testRate q w F D =
      liftHot (directValue q w F) - (1/2:ℝ) • hotOnly (vect q w F) +
        hotOnly (angularStep q w F D) := by
  funext i j
  fin_cases j <;> simp [testRate,liftHot,hotRateValue,hotOnly,angularStep]
  ring

theorem test_derivative (hu : u ∈ Ioc (0:ℝ) (77/1521)) (hn : 0 < N)
    (h : ∀ τ, HasDerivAt (fun r => U r τ) (D τ) u) (w : Tag) (i : Draw N) :
    HasPointDerivAt (fun r => hotOnly (vect (Rotation.root r) w (U r)) i)
      (boostVec chartDrift (hotOnly (vect (Rotation.root u) w (U u)) i)
        (testRate (Rotation.root u) w (U u) D i)) u := by
  rw [uncorrected_test]
  intro j
  fin_cases j
  · exact hotRateValue_deriv hu hn h w i
  · exact hasDerivAt_const _ _
  · exact hasDerivAt_const _ _

theorem test_cont (hu : u ∈ Ioc (0:ℝ) (77/1521)) (hn : 0 < N)
    (h : ∀ τ, ContinuousAt (fun r => U r τ) u)
    (w : Tag) (D : Rotation.Phase N) (i : Draw N) (j : Fin 3) :
    ContinuousAt (fun r => testRate (Rotation.root r) w (U r) D i j) u := by
  fin_cases j
  · exact (hotRateValue_cont hu hn h w D i).sub (continuousAt_const.mul
      (vect_cont hu hn (h (coin N i)) w.p w.r (plane N i) 0))
  · exact continuousAt_const
  · exact continuousAt_const

theorem running (hu : u ∈ Ioc (0:ℝ) (77/1521)) (hn : 0 < N) (hl : l ∈ Icc (0:ℝ) (1/4))
    (h : ∀ τ, HasDerivAt (fun r => U r τ) (D τ) u) (w : Tag) :
    FrameAt (chance N) chartDrift
      (fun r => commonCov (Rotation.root r) l N) (fun r => commonSlope (Rotation.root r) l N)
      (fun r => origin (Rotation.root r) w (U r)) (fun r => fast (Rotation.root r) w (U r) D)
      (fun r => hotOnly (vect (Rotation.root r) w (U r)))
      (fun r => testRate (Rotation.root r) w (U r) D) u :=
  ⟨common_proper hu hn hl,common_symmetric _ _ _,common_deriv hu hn l,
   origin_deriv hu hn h w,test_derivative hu hn h w,common_cont hu hn l,
   fun i j => moving_cont hu hn (h (coin N i)).continuousAt w.a w.p w.r (D (coin N i)) (plane N i) j,
   test_cont (U:=U) hu hn (fun τ => (h τ).continuousAt) w D⟩

#print axioms split_rate
#print axioms running

end TriEntropy
end
end Landau.Sharp
