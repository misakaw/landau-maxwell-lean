module
public import Sharp.TagHeatDerivative27
public import Sharp.ChordSlopes
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Plateau

variable {M : ℝ → Fin d → ℝ} {φ : Space d → ℝ} {z : Space d} {b : ℝ}

theorem flat_D (h : φ =ᶠ[𝓝 z] (fun _ => b)) (i : Fin d) :
    D i φ =ᶠ[𝓝 z] (fun _ => 0) := by
  filter_upwards [h.fderiv (𝕜 := ℝ)] with x hx
  rw [D,hx,fderiv_const_apply]
  rfl

theorem flat_backward (hd : 2 ≤ d) (hφ : ContDiff ℝ ∞ φ)
    (h : φ =ᶠ[𝓝 z] (fun _ => b)) (N : Space d) :
    Landau.Velocity.backward N φ =ᶠ[𝓝 z] (fun _ => 0) := by
  have h₁ : ∀ᶠ x in 𝓝 z, ∀ i, D i φ x = 0 :=
    eventually_all.mpr (fun i => flat_D h i)
  have h₂ : ∀ᶠ x in 𝓝 z, ∀ i j, D i (D j φ) x = 0 :=
    eventually_all.mpr (fun i => eventually_all.mpr (fun j => flat_D (flat_D h j) i))
  filter_upwards [h₁,h₂] with x hx hy
  simp [backward_expansion N x hd hφ,hx,hy]

theorem first (h : LinearLaw M ν) (h₀ : ν 0 = Measure.dirac z)
    (hM : ∀ i, Continuous (fun s => M s i))
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hf : φ =ᶠ[𝓝 z] (fun _ => b)) :
    Tendsto (fun t => (pairing (ν t) φ-b)/t) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have hp := (h.cont φ hφ.continuous hc).continuousWithinAt
    (show (0:ℝ) ∈ Ici 0 by exact le_rfl)
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hu := (tag_rhs_cont hφ hc hM h.prob h.cont).continuousWithinAt
    (show (0:ℝ) ∈ Ici 0 by exact le_rfl)
  refine HasDerivAt.lhopital_zero_nhdsGT
    (f' := fun t => pairing (ν t) (Landau.Velocity.backward (M t) φ))
    (g' := fun _ => 1) ?_ (Eventually.of_forall fun t => hasDerivAt_id' t)
    (Eventually.of_forall fun _ => one_ne_zero) ?_ ht ?_
  · filter_upwards [self_mem_nhdsWithin] with t hpos
    exact (tagLinear_fixedTest_deriv h hM hφ hc hpos).sub_const b
  · have hh := (hp.mono Ioi_subset_Ici_self).tendsto.sub_const b
    simpa only [pairing,h₀,integral_dirac,hf.self_of_nhds,sub_self] using hh
  have hh := (hu.mono Ioi_subset_Ici_self).tendsto
  simpa only [div_one,pairing,h₀,integral_dirac,(flat_backward h.dim hφ hf (M 0)).self_of_nhds]
    using hh

#print axioms flat_backward
#print axioms first

end Plateau

end
end Landau.Sharp
