module
public import Sharp.Four28Short
public import Sharp.HigherBeam28HeatLimits
public import Sharp.Beam28Frame
public import Sharp.TubeLower28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Dual

open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

namespace Four
open Delta Delta.Axes Line
variable {k : Fin 4} {T : ℝ}

open Landau.Velocity.Walk

theorem axial :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ (ξ : Curve 4), MomentFlow ξ →
      ∀ k, AxialData (ξ 0) k → ScaledD ξ t ≤ 5 :=
  early heatLocal_bounds

def LineBound (a B : ℝ) : Prop :=
  ∀ ν : Curve 4, Weak ν → Normalized (ν 0) →
    ∀ w : Space 4, r2 w = 1 → Thin.transverse (ν 0) w = 0 →
      ∀ t ∈ Ioc 0 a, ScaledD ν t ≤ B

theorem line : ∃ a > 0, LineBound a 5 := by
  obtain ⟨a,ha,hu⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp axial
  refine ⟨a,ha,?_⟩
  intro ξ hv hn w hw hz t ht
  obtain ⟨η,k,hm,hk,he⟩ := axial_of_line hv hn hw hz
  rw [← he t ht.1]
  exact hu ht η hm k hk

theorem beam_line (i : Fin 4) :
    Thin.transverse (Beams.pair i).start (e i) = 0 := by
  have hz := Tube.beam_zero i
  rw [diffusivity,div_eq_zero_iff] at hz
  have hu := hz.resolve_right (order_pos (by decide : 2 ≤ 4)).ne'
  rw [Thin.transverse_eq (Beams.standard i).normalized]
  simp only [vdot_basis_left,sq]
  exact hu

theorem approach {B τ : ℝ} (hb : B < 5) (hτ : 0 < τ) :
    ∃ (ν : Curve 4) (w : Space 4) (t : ℝ), Weak ν ∧ Normalized (ν 0) ∧
      r2 w = 1 ∧ Thin.transverse (ν 0) w = 0 ∧ 0 < t ∧ t < τ ∧ B < ScaledD ν t := by
  let i : Fin 4 := 0
  have hd : 2 ≤ 4 := by decide
  obtain ⟨ν,hv,he⟩ := (Beams.standard i).existence hd
  have hw := hv.toNormalizedWeak.toWeak
  have hl := (hw.atomic (static_estimate hd) (Beams.standard i).normalized he).exponential
  rw [Beams.exceptional i hd,show ((4:ℕ):ℝ)+1 = 5 by norm_num] at hl
  obtain ⟨s,hs,hb',hs'⟩ := ((show ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s from self_mem_nhdsWithin).and
    ((hl.eventually (lt_mem_nhds hb)).and (show ∀ᶠ s in 𝓝[>] (0:ℝ), s < τ from mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hτ)))).exists
  exact ⟨ν,e i,s,hw,he.symm ▸ (Beams.standard i).normalized,basis_r2 i,
    by rw [he];exact beam_line i,hs,hs',hb'⟩

/-- A uniform short-time result on the exact line-supported class. -/
theorem sharp : ∃ a > 0, IsLeast {B : ℝ | LineBound a B} 5 := by
  obtain ⟨a,ha,hh⟩ := line
  refine ⟨a,ha,hh,?_⟩
  intro B h
  by_contra! hb
  obtain ⟨ν,w,t,hv,hn,hw,hz,ht,hs,hx⟩ := approach hb ha
  exact hx.not_ge (h ν hv hn w hw hz t ⟨ht,hs.le⟩)

#print axioms axial
#print axioms line
#print axioms sharp

end Four

end Dual

end
end Landau.Sharp
