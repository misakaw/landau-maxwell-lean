module
public import Sharp.PinForm29Expand
public import Sharp.AxialMix29Base
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace PinForm
variable {d : ℕ}

open ProbabilityTheory
open scoped NNReal Matrix BigOperators
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {q : ℕ}
  {B : Fin q → ℝ≥0 → Ω → ℝ} {X : ℝ≥0 → Ω → ℝ} {o : Ω}
  {z u w : Space q} {a b c t : ℝ}

/-- A family of independent Brownian motions to be pinned. -/
structure Ensemble (Ω : Type*) [MeasurableSpace Ω] (q : ℕ) where
  law : Measure Ω
  sample : Fin q → ℝ≥0 → Ω → ℝ
  prob : IsProbabilityMeasure law
  brown : ∀ i, IsBrownianReal (sample i) law
  independent : iIndepFun (fun i o t => sample i t o) law

attribute [instance] Ensemble.prob

variable (E : Ensemble Ω q)

def stats (i : Fin q) (a : ℝ) :=
  (stats_meas (E.brown i) a).mk (bridgeStats (E.sample i) a)

def baseline (w : Space q) (o : Ω) :=
  ∑ i, evalStats (w i) (stats E i 0 o)

def vector (o : Ω) : Space q := fun i =>
  evalStats (-1) (stats E i 1 o) - (stats E i 0 o).1 - 1/3

def flow (w z : Space q) (r : ℝ) (o : Ω) :=
  baseline E w o + r + z ⬝ᵥ vector E o

def guarded (c : ℝ) (w z : Space q) (r : ℝ) (o : Ω) :=
  c + max 0 (flow E w z r o)

def variance (c : ℝ) (z w : Space q) :=
  guarded E c (z+w) z ((r2 z + z ⬝ᵥ (z+w))/3)

@[fun_prop] theorem stats_measurable (i : Fin q) (a : ℝ) :
    Measurable (stats E i a) := (stats_meas (E.brown i) a).measurable_mk

@[fun_prop] theorem vector_measurable : Measurable (vector E) := by
  unfold vector evalStats
  fun_prop

theorem guarded_meas {Y : Type*} [MeasurableSpace Y]
    {f g : Y → Space q} {r : Y → ℝ} (hf : Measurable f) (hg : Measurable g) (hr : Measurable r)
    (c : ℝ) :
    Measurable (Function.uncurry (fun y => guarded E c (f y) (g y) (r y))) := by
  unfold Function.uncurry guarded flow baseline evalStats dotProduct
  fun_prop

theorem variance_meas (c : ℝ) (z : Space q) :
    Measurable (Function.uncurry (variance E c z)) := by
  unfold variance
  refine guarded_meas E ?_ measurable_const ?_ c
  · fun_prop
  unfold dotProduct
  fun_prop

theorem guarded_valid (hc : 0 < c) (w z : Space q) (r : ℝ) :
    AxialMix.Valid c (guarded E c w z r) := by
  refine ⟨hc,fun _ => le_add_of_nonneg_right (le_max_left _ _),?_⟩
  unfold guarded flow baseline dotProduct evalStats
  fun_prop

theorem valid (hc : 0 < c) (z w : Space q) : AxialMix.Valid c (variance E c z w) :=
  guarded_valid E hc _ _ _

#print axioms variance_meas
#print axioms valid

end PinForm
end
end Landau.Sharp
