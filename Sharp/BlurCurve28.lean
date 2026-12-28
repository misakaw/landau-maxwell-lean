module
public import Sharp.BlurSystem28
public import Sharp.LinearPoint28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Blur

open Landau.Dynamics Landau.Velocity.Atom

variable {x y z : Space d} {α β q δ : ℝ}


variable {M N : ℝ → Space d} (hM : ∀ i, Continuous (fun t => M t i))
    (hN : ∀ i, Continuous (fun t => N t i))
    (ha : 0 ≤ a) (hn : ∀ t i, N t i = a^2 * M t i)

include ha hn


variable [NeZero d]

theorem curve_scale (hc : (maxwellSystem M hM).Controlled)
    (hc' : (maxwellSystem N hN).Controlled) (x : Space d) (ht : 0 ≤ t) :
    MeasurePreserving (fun z => a • z)
      ((maxwellSystem M hM).curve (Measure.dirac x) 1 t)
      ((maxwellSystem N hN).curve (Measure.dirac (a • x)) 1 t) := by
  let S := maxwellSystem M hM
  let T := maxwellSystem N hN
  have := S.curve_prob (μ := Measure.dirac x) 1 t
  have := T.curve_prob (μ := Measure.dirac (a • x)) 1 t
  have hl : Continuous (fun z : Space d => a • z) := by fun_prop
  refine ⟨hl.measurable,?_⟩
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  have hf : Continuous f := f.continuous
  obtain ⟨B,hB⟩ := f.2.exists_bound_of_continuous hf
  rw [integral_map hl.measurable.aemeasurable hf.aestronglyMeasurable]
  obtain ⟨C,hC⟩ := hc t ht
  obtain ⟨D,hD⟩ := hc' t ht
  have h₁ := pair_limit (hC.grid_limit (dirac_second x) zero_lt_one ⟨ht,le_rfl⟩)
    (hf.comp hl) (fun y => hB (a • y))
  have h₂ := pair_limit (hD.grid_limit (dirac_second (a • x)) zero_lt_one ⟨ht,le_rfl⟩)
    hf hB
  exact tendsto_nhds_unique_of_eventuallyEq h₁ h₂ (Eventually.of_forall fun n =>
    grid_scale hM hN ha hn x (mesh 1 n) (grid (mesh 1 n) t) hf hB)

omit hn
variable {ρ : Measure (Space d)}

theorem residual_scale (hd : 2 ≤ d) (hρ : Standard ρ) (hμ : Standard μ)
    (hδ : MinDiffusion μ δ) (hm : ∀ i, diffusivity μ i = δ + a^2 * diffusivity ρ i)
    (x : Space d) (ht : 0 ≤ t) :
    MeasurePreserving (fun z => a • z) (tagResidualCurve ρ 0 x t)
      (tagResidualCurve μ δ (a • x) t) := by
  apply curve_scale (tagResidual_cont ρ 0) (tagResidual_cont μ δ) ha _ _ _ x ht
  · intro s i
    rw [tagResidual,tagResidual,hm]
    ring
  · exact tagResidual_controlled hd (tagResidual_cont ρ 0)
      (fun s _ i => tagResidual_nonneg ρ hρ (hρ.diffusivity_nonneg hd) i s)
      (fun s hs i => tagResidual_le_two ρ hρ hd le_rfl i s hs)
  · exact tagResidual_controlled hd (tagResidual_cont μ δ)
      (fun s _ i => tagResidual_nonneg μ hμ hδ.2.2 i s)
      (fun s hs i => tagResidual_le_two μ hμ hd hδ.1 i s hs)

#print axioms residual_scale

end Blur

end
end Landau.Sharp
