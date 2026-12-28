module
public import Sharp.ShiftScale28
public import Sharp.ShiftEquivariant28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Shift

open Landau.Dynamics Landau.Velocity.Atom


variable [NeZero d] {j : Fin d} {x w : Space d} {E : Experiment d} {K : ℝ}

theorem source_mem (E : Experiment d) (hd : 2 ≤ d) (hs : Standard μ)
    (ht : 0 < t) (x : Space d) (i : Fin d) : MemLp (fun w => source E μ t x w i) 2 E.P :=
  (((tagResidualSystem_linear_solution hs hd le_rfl (hs.diffusivity_nonneg hd) x).second
    t ht.le).velocity i).comp_measurePreserving (source_preserving E μ t ht.le x)

theorem aligned (hd : 2 ≤ d) (ht : 0 < t) (E : Experiment d)
    (μ : Measure (Space d)) (x w : Space d) (z : ℝ) (p : Records d) :
    place (noiseScale d t) (source E μ t x) (scaledV E μ t w) z p =
      source E μ t (x + (Real.sqrt t*z) • w) p - (Real.sqrt t*z) • w := by
  rw [source_aff,place,scaledV,smul_smul,multiplier]
  have hn := (noise_pos hd ht).ne'
  rw [show noiseScale d t * z * (Real.sqrt t / noiseScale d t) = Real.sqrt t*z by field_simp]

/-- Subtracting the deterministic transverse translation leaves only
the motion of the common linear part. -/
theorem translated_centers (hd : 2 ≤ d) (ht : 0 < t) (E : Experiment d)
    (μ : Measure (Space d)) (x w : Space d) (z : ℝ) :
    MeasurePreserving (fun y => y - (Real.sqrt t*z) • w)
      (tagResidualCurve μ 0 (x+(Real.sqrt t*z) • w) t)
      (centers E.P (noiseScale d t) (source E μ t x) (scaledV E μ t w) z) := by
  have hp := source_preserving E μ t ht.le (x + (Real.sqrt t*z) • w)
  have hm : Measurable (fun y : Space d => y - (Real.sqrt t*z) • w) := by fun_prop
  refine ⟨hm,?_⟩
  rw [← hp.map_eq,Measure.map_map hm hp.measurable,centers]
  exact congrArg (fun f => E.P.map f) (funext fun p => (aligned hd ht E μ x w z p).symm)

omit [NeZero d] in
theorem mirrored_label (j : Fin d) (hw : w j = 0) (a t z : ℝ) :
    mirror j (a • e j + (Real.sqrt t*z) • w) =
      a • e j + (Real.sqrt t*(-z)) • w := by
  rw [mirror_add,mirror_axis,mirror_smul,mirror_transverse j hw,smul_neg,mul_neg,neg_smul]

#print axioms translated_centers

end Shift

end
end Landau.Sharp
