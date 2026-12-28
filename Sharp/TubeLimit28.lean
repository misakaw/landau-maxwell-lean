module
public import Sharp.TubeUpper28
public import Sharp.TubeLower28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Tube

open Landau.Dynamics Landau.Velocity.Atom

variable {f : ℝ → Space d → ℝ} {C δ : ℝ} {i : Fin d}

/-- At every positive time the supremum is over the original smooth,
strictly positive, normalized density solutions. The restriction concerns
only the initial covariance. The width may shrink arbitrarily fast. -/
theorem sharp_limit (hd : 2 ≤ d) {η : ℝ → ℝ}
    (hpos : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < η t)
    (hη : Tendsto (fun t => η t/t) (𝓝[>] (0:ℝ)) (𝓝 0)) :
    Tendsto (fun t => scaled d (η t) t) (𝓝[>] (0:ℝ)) (𝓝 ((d:ℝ)+1)) := by
  refine tendsto_order.mpr ⟨fun _ hc => beam_below hd hpos hc,?_⟩
  intro C hc
  obtain ⟨B,hB,hB'⟩ := exists_between hc
  exact (upper_eventually hd hη hB).mono (fun _ ht => ht.trans_lt hB')

theorem quadratic_limit (hd : 2 ≤ d) (ha : 0 < a) :
    Tendsto (fun t => scaled d (a*t^2) t) (𝓝[>] (0:ℝ)) (𝓝 ((d:ℝ)+1)) := by
  apply sharp_limit hd
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have : 0 < t := ht
    positivity
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hh := ht.const_mul a
  rw [mul_zero] at hh
  refine hh.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have : 0 < t := ht
  field_simp

/-- No support or extra integrability hypothesis on the moving family. -/
theorem all_moving {ι : Type*} {l : Filter ι} {τ : ι → ℝ} {ξ : ι → Curve d}
    (hd : 2 ≤ d) (h : Tendsto τ l (𝓝[>] 0)) (hξ : ∀ᶠ n in l, MomentFlow (ξ n))
    (he : ∀ᶠ n in l, MinDiffusion (ξ n 0) (diffusivity (ξ n 0) i))
    (hδ : Tendsto (fun n => diffusivity (ξ n 0) i/τ n) l (𝓝 0))
    (hC : (d:ℝ)+1 < C) :
    ∀ᶠ n in l, ScaledD (ξ n) (τ n) < C := by
  have hs : ∀ᶠ n in l, Standard (ξ n 0) := hξ.mono fun _ hv => hv.normal 0 le_rfl
  have hl := Small.scaled_limit hd hs le_rfl h hδ
  have heq : 2*Small.hotCost (relaxationRate d) 0 = 2 := by
    simpa using Small.hotCost_formula (relaxationRate_pos hd) (le_refl 0)
  rw [heq,show order d+2 = (d:ℝ)+1 by unfold order; ring] at hl
  filter_upwards [h.eventually self_mem_nhdsWithin,hξ,he,hl.eventually (gt_mem_nhds hC)]
    with n hn hv hi hc
  exact (Small.dissipation_le_offer hv rfl hn hi).trans_lt hc

#print axioms sharp_limit
#print axioms quadratic_limit
#print axioms all_moving

end Tube

end
end Landau.Sharp
