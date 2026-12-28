module
public import Sharp.ShiftStep28
public import Landau.FlowLaw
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


variable (j : Fin d)
variable {M : ℝ → Fin d → ℝ} (hM : ∀ i, Continuous (fun s => M s i))

variable [NeZero d]

theorem law_mirror (x : Space d) (δ : ℝ) (k : ℕ)
    {f : Space d → ℝ} {B : ℝ} (hf : Continuous f) (hb : ∀ x, ‖f x‖ ≤ B) :
    pairing ((maxwellSystem M hM).law (Measure.dirac x) δ k) (f ∘ mirror j) =
      pairing ((maxwellSystem M hM).law (Measure.dirac (mirror j x)) δ k) f := by
  let S := maxwellSystem M hM
  induction k generalizing f with
  | zero => simp [pairing,System.law_zero]
  | succ k ih =>
    rw [S.test_step (hf.comp (mirror_cont j)) (fun y => hb (mirror j y)),S.test_step hf hb]
    have he : S.average δ (k*δ) (f ∘ mirror j) = S.average δ (k*δ) f ∘ mirror j :=
      funext (mirror_average j hM δ (k*δ) f)
    rw [he]
    exact ih (S.average_continuous _ _ hf) (S.average_le _ _ hb)

/-- The same refinement filter is used on both sides, before uniqueness
of the limiting evolution is invoked. -/
theorem curve_mirror (hc : (maxwellSystem M hM).Controlled) (x : Space d) (ht : 0 ≤ t) :
    MeasurePreserving (mirror j)
      ((maxwellSystem M hM).curve (Measure.dirac x) 1 t)
      ((maxwellSystem M hM).curve (Measure.dirac (mirror j x)) 1 t) := by
  let S := maxwellSystem M hM
  have := S.curve_prob (μ := Measure.dirac x) 1 t
  have := S.curve_prob (μ := Measure.dirac (mirror j x)) 1 t
  refine ⟨(mirror_cont j).measurable,?_⟩
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  have hf : Continuous f := f.continuous
  obtain ⟨B,hB⟩ := f.2.exists_bound_of_continuous hf
  rw [integral_map (mirror_cont j).measurable.aemeasurable hf.aestronglyMeasurable]
  obtain ⟨C,hC⟩ := hc t ht
  have h₁ := pair_limit (hC.grid_limit (dirac_second x) zero_lt_one ⟨ht,le_rfl⟩)
    (hf.comp (mirror_cont j)) (fun y => hB (mirror j y))
  have h₂ := pair_limit (hC.grid_limit (dirac_second (mirror j x)) zero_lt_one ⟨ht,le_rfl⟩)
    hf hB
  exact tendsto_nhds_unique_of_eventuallyEq h₁ h₂ (Eventually.of_forall fun n =>
    law_mirror j hM x (mesh 1 n) (grid (mesh 1 n) t) hf hB)

theorem residual_mirror (hd : 2 ≤ d) (hμ : Standard μ) (ht : 0 ≤ t) (x : Space d) :
    MeasurePreserving (mirror j) (tagResidualCurve μ 0 x t)
      (tagResidualCurve μ 0 (mirror j x) t) := by
  apply curve_mirror j (tagResidual_cont μ 0) _ x ht
  exact tagResidual_controlled hd (tagResidual_cont μ 0)
    (fun u _ i => tagResidual_nonneg μ hμ (hμ.diffusivity_nonneg hd) i u)
    (fun u hu i => tagResidual_le_two μ hμ hd le_rfl i u hu)

#print axioms residual_mirror

end Shift

end
end Landau.Sharp
