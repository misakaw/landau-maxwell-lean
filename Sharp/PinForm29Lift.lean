module
public import Sharp.PinForm29Fiber
public import Sharp.AxialMix29Joint
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 360000
set_option maxRecDepth 4096

namespace PinForm
variable {d : ℕ}

open ProbabilityTheory
open scoped NNReal Matrix BigOperators
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {q : ℕ}
  {B : Fin q → ℝ≥0 → Ω → ℝ} {X : ℝ≥0 → Ω → ℝ} {o : Ω}
  {z w : Space q} {a b c t : ℝ}
variable (E : Ensemble Ω q)

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} {W : Y → Space q} {u : Y → ℝ}

theorem pull {Z : Type*} [MeasurableSpace Z] {F : Z → Ω → ℝ} {f : Y → Z}
    (hm : Measurable (Function.uncurry F)) (hf : Measurable f) :
    Measurable (Function.uncurry (fun y => F (f y))) := by
  exact hm.comp ((hf.comp measurable_fst).prodMk measurable_snd)

theorem slope_lp (hc : 0 < c) (z : Space q)
    (hw : Measurable W) (hu : Measurable u) (hl : MemLp u 2 ν) :
    MemLp (fun y => slope E c z (W y) (u y)) 2 ν := by
  let H : Y → Ω → ℝ := fun y => variance E c z (W y)
  have hm : Measurable (Function.uncurry H) := pull (variance_meas E c z) hw
  have hv : ∀ y, AxialMix.Valid c (H y) := fun y => valid E hc z (W y)
  unfold slope
  exact AxialMix.score_lp (F:=H) (ν:=ν) (u:=u) E.law hm hv hu hl

#print axioms slope_lp

end PinForm
end
end Landau.Sharp
