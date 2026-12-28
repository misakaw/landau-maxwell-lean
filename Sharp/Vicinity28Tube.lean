module
public import Sharp.Vicinity28Lift
public import Sharp.Vicinity28Strip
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

namespace Three

/-- For any positive lower time cutoff a single tube of initial laws
works for every later time, without an upper time cutoff. -/
theorem near_line (ha : 0 < a) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (ν : Curve 3), Weak ν → Normalized (ν 0) →
      ∀ w : Space 3, r2 w = 1 → Thin.transverse (ν 0) w ≤ ε →
        ∀ t, a ≤ t → ScaledD ν t ≤ 4 := by
  have hb := lt_min ha gate_pos
  have hx : ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ,hδ,hs⟩ := (hx.and (Vicinity.strip3 hb)).exists
  have hd := order_pos (by decide : 2 ≤ 3)
  refine ⟨order 3*δ,mul_pos hd hδ,?_⟩
  intro ν hv hn w hw he t ht
  obtain ⟨ξ,k,hm,hk,hE,hident⟩ := line_frame hv hn hw
  have hD := (mul_le_mul_iff_right₀ hd).mp (hE.trans he)
  have hu (u : ℝ) (h : u ∈ Icc (min a gate) gate) : ScaledD ξ u ≤ 4 := by
    have hh := Vicinity.transfer hm hk hD (hb.trans_le h.1)
      (fun ρ hρ hξ => hs k ρ hρ hξ u h)
    norm_num at hh
    exact hh
  rw [← hident t (ha.trans_le ht)]
  rcases le_total t gate with h|h
  · exact hu t ⟨(min_le_left a gate).trans ht,h⟩
  exact FastLateD3.actual_continue hm gate_pos h gate_scale.ge
    (hu gate ⟨min_le_right a gate,le_rfl⟩)

#print axioms near_line

end Three

end Dual

end
end Landau.Sharp
