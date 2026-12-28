module
public import Sharp.Beam28Weak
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

variable {n m l : ℕ} {f g : Space d → ℝ} {i j : Fin d}

open Landau.Velocity.Walk

namespace Three

def LineBound (B : ℝ) : Prop :=
  ∀ (ν : Curve 3), Weak ν → Normalized (ν 0) →
    ∀ w : Space 3, r2 w = 1 → Thin.transverse (ν 0) w = 0 →
      ∀ t, 0 < t → ScaledD ν t ≤ B

theorem beam_line (i : Fin 3) :
    Thin.transverse (Beams.pair i).start (e i) = 0 := by
  have hz := Tube.beam_zero i
  rw [diffusivity,div_eq_zero_iff] at hz
  have hu := hz.resolve_right (order_pos (by decide : 2 ≤ 3)).ne'
  rw [Thin.transverse_eq (Beams.standard i).normalized]
  simp only [vdot_basis_left,sq]
  exact hu

theorem approach {B τ : ℝ} (hb : B < 4) (hτ : 0 < τ) :
    ∃ (ν : Curve 3) (w : Space 3) (t : ℝ), Weak ν ∧ Normalized (ν 0) ∧
      r2 w = 1 ∧ Thin.transverse (ν 0) w = 0 ∧ 0 < t ∧ t < τ ∧ B < ScaledD ν t := by
  let i : Fin 3 := 0
  have hd : 2 ≤ 3 := by decide
  obtain ⟨ν,hv,he⟩ := (Beams.standard i).existence hd
  have hw := hv.toNormalizedWeak.toWeak
  have hl := (hw.atomic (static_estimate hd) (Beams.standard i).normalized he).exponential
  rw [Beams.exceptional i hd,show ((3:ℕ):ℝ)+1 = 4 by norm_num] at hl
  obtain ⟨s,hs,hb',hs'⟩ := ((show ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s from self_mem_nhdsWithin).and
    ((hl.eventually (lt_mem_nhds hb)).and (show ∀ᶠ s in 𝓝[>] (0:ℝ), s < τ from mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hτ)))).exists
  exact ⟨ν,e i,s,hw,he.symm ▸ (Beams.standard i).normalized,basis_r2 i,
    by rw [he];exact beam_line i,hs,hs',hb'⟩

/-- The optimal uniform constant restricted to line-supported initial
laws. The two-beam lower bound can be approached at arbitrarily small times. -/
theorem sharp_line : IsLeast {B : ℝ | LineBound B} 4 := by
  refine ⟨fun _ hv hn _ hw hz _ ht => line hv hn hw hz ht,?_⟩
  intro B h
  by_contra! hb
  obtain ⟨ν,w,t,hv,hn,hw,hz,ht,_,hh⟩ := approach hb zero_lt_one
  exact hh.not_ge (h ν hv hn w hw hz t ht)

#print axioms approach
#print axioms sharp_line

end Three

end Dual

end
end Landau.Sharp
