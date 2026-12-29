module
public import Sharp.ShadowLaw29Approach
public import Sharp.Draw29Transfer
public import Sharp.SignKernel29Reconcile
public import Sharp.FrameLaw29Tests
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace ShadowLaw
variable {d : ℕ}

open Landau.Sharp.Dual Dual.SplitHeat Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open Landau.Velocity.Walk
open March (Grid)
open BeamModel (beta)
open Tangent (base side)
open scoped Matrix BigOperators
variable {q : ℕ} {k i j : Fin (q+1)} {n N : ℕ}
    {r s t b l h θ : ℝ} {x u z v : Space (q+1)}
open Landau.Sharp.Tangent (left proc localStep)
variable {g : Grid 1} {H : ℕ → Grid 1}
open Increment (drivers pack State)
variable (E : Experiment (q+1))
open Vista (hotAt coldAt Strip)
open Reference (coefficient)
variable {T δ w : ℝ} {G : ℕ → Grid T} {p : Space (q+1) → ℝ}

theorem signal_lp (he : E.ContinuousPaths) (hq : 0 < q)
    (k : Fin (q+1)) (z : Space (q+1)) : MemLp (signal E k z 1) 2 E.P := by
  have hg := Flux.regular_fine (show (0:ℝ) ≤ 1 by norm_num)
  have ht := approaches E he hq hg k 0 0 z 0 rfl
  have hp := Increment.Test.coord (d:=q+1) (some none)
  have hi := (Draw.read_test (by omega) (Experiment.driving he) hg ht (hp.mul hp)).1
  apply (memLp_two_iff_integrable_sq (measurable_signal E k z 1).aestronglyMeasurable).mpr
  simp only [sq]
  exact hi

theorem cold_zero (δ T : ℝ) (k : Fin (q+1)) (x : Space (q+1)) :
    coldAt δ T k x k = 0 := by simp [coldAt,Shift.off_axis]

def initial (k : Fin (q+1)) (x : Space (q+1)) (T δ : ℝ) :=
  input k (hotAt δ T k x) (coldAt δ T k x)

def finer (k : Fin (q+1)) (x : Space (q+1)) (T δ : ℝ) :=
  observation k (δ/scale T) (initial k x T δ) (coldAt δ T k x)

def observed (k : Fin (q+1)) (x : Space (q+1)) (T δ : ℝ) :=
  outcome E k (hotAt δ T k x) (δ/scale T) (coldAt δ T k x)

def tilt (k : Fin (q+1)) (x : Space (q+1)) (T : ℝ) :=
  signal E k (coefficient (q+1) T • x) 1

theorem observed_law (k : Fin (q+1)) (x : Space (q+1)) (T δ : ℝ) :
    MeasurePreserving (observed E k x T δ) E.P (finer k x T δ) :=
  preservation E k _ _ _

instance (k : Fin (q+1)) (x : Space (q+1)) (T δ : ℝ) :
    IsProbabilityMeasure (finer k x T δ) := by unfold finer; infer_instance

theorem tests (he : E.ContinuousPaths) (hu : Strip (q+1) T δ w) (hg : March.Fine G)
    (k : Fin (q+1)) (x : Space (q+1)) :
    FrameLaw.Tests k x δ G (finer k x T δ) E.P (observed E k x T δ) (tilt E k x T) := by
  have hd := hu.dim
  have hq : 0 < q := by omega
  have hl := (Hinge.relative_mem hu.time (Ioc_subset_Icc_self hu.range)).1
  have hG := Intrinsic.fine hd hu.time hg
  let z := coefficient (q+1) T • x
  have ht := approaches E he hq hG k (hotAt δ T k x) (δ/scale T) z (coldAt δ T k x)
    (cold_zero δ T k x)
  intro n p hp
  obtain ⟨F,hF⟩ := Moment.exists_rep hp
  have hw {p : State (q+1) → ℝ} (hp : Increment.Test p) := Draw.transfer (show 2 ≤ q+1 by omega) (Experiment.driving he) hG hl ht hp
  refine ⟨F,hF,?_,?_⟩
  · have hy := observed_law E k x T δ
    rw [← hy.map_eq,integral_map hy.measurable.aemeasurable hp.smooth.continuous.aestronglyMeasurable]
    simp only [← SignKernel.physical_plain hd hu.time hl k x z _ hF]
    exact hw (Increment.Test.view_test hp)
  exact (hw (Increment.Test.weighted hp)).congr' (Eventually.of_forall fun n =>
    SignKernel.physical_biased hd hu.time hl k x z (G n) hF hp)

#print axioms signal_lp
#print axioms observed_law
#print axioms tests

end ShadowLaw
end
end Landau.Sharp
