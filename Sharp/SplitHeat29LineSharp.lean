module
public import Sharp.SplitHeat29LineUniform
public import Sharp.TubeLower28
public import Sharp.Planar28Exact
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Dual
open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

namespace SplitHeat

namespace BeamModel
open Turn Two Landau.Velocity.Walk
variable {i j k : Fin d} {T : ℝ} {G : Profile} {p : Space d}

def LineBound (d : ℕ) (a B : ℝ) : Prop :=
  ∀ ν : Curve d, Weak ν → Normalized (ν 0) →
    ∀ w : Space d, r2 w = 1 → Thin.transverse (ν 0) w = 0 →
      ∀ t ∈ Ioc 0 a, ScaledD ν t ≤ B

theorem line (hd : 2 ≤ d) : ∃ a > 0, LineBound d a ((d:ℝ)+1) := by
  rcases hd.eq_or_lt with hd|hd
  · subst d
    refine ⟨1,one_pos,?_⟩
    intro ξ hv hn _ _ _ t ht
    norm_num
    exact Planar.weak_bound hv hn ht.1
  obtain ⟨a,ha,hu⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (trial hd)
  refine ⟨a,ha,?_⟩
  intro ξ hv hn w hw hz t ht
  exact (hu ht).line hv hn hw hz ht.1

theorem beam_line (hd : 2 ≤ d) (i : Fin d) :
    Thin.transverse (Beams.pair i).start (e i) = 0 := by
  have hz := Tube.beam_zero i
  rw [diffusivity,div_eq_zero_iff] at hz
  have hu := hz.resolve_right (order_pos hd).ne'
  rw [Thin.transverse_eq (Beams.standard i).normalized]
  simp only [vdot_basis_left,sq]
  exact hu

theorem approach (hd : 2 ≤ d) {B τ : ℝ} (hb : B < (d:ℝ)+1) (hτ : 0 < τ) :
    ∃ (ν : Curve d) (w : Space d) (t : ℝ), Weak ν ∧ Normalized (ν 0) ∧
      r2 w = 1 ∧ Thin.transverse (ν 0) w = 0 ∧ 0 < t ∧ t < τ ∧ B < ScaledD ν t := by
  let i : Fin d := ⟨0,by omega⟩
  obtain ⟨ν,hv,he⟩ := (Beams.standard i).existence hd
  have hw := hv.toNormalizedWeak.toWeak
  have hl := (hw.atomic (static_estimate hd) (Beams.standard i).normalized he).exponential
  rw [Beams.exceptional i hd] at hl
  obtain ⟨s,hs,hb',hs'⟩ := ((show ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s from self_mem_nhdsWithin).and
    ((hl.eventually (lt_mem_nhds hb)).and (show ∀ᶠ s in 𝓝[>] (0:ℝ), s < τ from mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hτ)))).exists
  exact ⟨ν,e i,s,hw,he.symm ▸ (Beams.standard i).normalized,basis_r2 i,
    by rw [he];exact beam_line hd i,hs,hs',hb'⟩

/-- A uniform short-time result on the exact line-supported class. -/
theorem sharp (hd : 2 ≤ d) : ∃ a > 0, IsLeast {B : ℝ | LineBound d a B} ((d:ℝ)+1) := by
  obtain ⟨a,ha,hh⟩ := line hd
  refine ⟨a,ha,hh,?_⟩
  intro B h
  by_contra! hb
  obtain ⟨ν,w,t,hv,hn,hw,hz,ht,hs,hx⟩ := approach hd hb ha
  exact hx.not_ge (h ν hv hn w hw hz t ⟨ht,hs.le⟩)

#print axioms line
#print axioms approach
#print axioms sharp

end BeamModel

end SplitHeat
end Dual
end
end Landau.Sharp
