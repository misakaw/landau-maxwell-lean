module
public import Sharp.Early28Small
public import Sharp.Vicinity28Paper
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

namespace Early
open Delta
variable {μ₀ : Measure (Space 3)} {k i j : Fin 3} {T : ℝ}

open Landau.Velocity.Walk

/-- A uniform interval in time and a uniform neighborhood of line data. -/
structure Window (a b : ℝ) : Prop where
  time : 0 < a
  width : 0 < b
  gate : a < Three.gate
  outer : b < 1/5
  early : ∀ ξ : Curve 3, Weak ξ → Normalized (ξ 0) →
    ∀ t ∈ Ioc 0 a, ScaledD ξ t ≤ 4
  near : ∀ ξ : Curve 3, Weak ξ → Normalized (ξ 0) →
    ∀ w : Space 3, r2 w = 1 → Thin.transverse (ξ 0) w ≤ order 3*b →
      ∀ t, 0 < t → ScaledD ξ t ≤ 4

theorem window_of_expansion (H : Expansion) : ∃ a b, Window a b := by
  obtain ⟨r,hr,hu⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (weak_of_expansion H)
  let a := min r (Three.gate/2)
  have h₀ := Three.gate_pos
  have ha : 0 < a := lt_min hr (by positivity)
  have hs (ξ : Curve 3) (hv : Weak ξ) (hn : Normalized (ξ 0)) (t : ℝ) (ht : t ∈ Ioc 0 a) :
      ScaledD ξ t ≤ 4 := hu (show t ∈ Ioc 0 r from
        ⟨ht.1,ht.2.trans (min_le_left _ _)⟩) ξ hv hn
  obtain ⟨ε,hε,hf⟩ := Three.near_line ha
  let b := min (ε/order 3) (1/10)
  have hq := order_pos h3
  have hb : 0 < b := lt_min (div_pos hε hq) (by norm_num)
  refine ⟨a,b,ha,hb,lt_of_le_of_lt (min_le_right _ _) (by linarith),
    lt_of_le_of_lt (min_le_right _ _) (by norm_num),hs,?_⟩
  intro ξ hv hn w hw he t ht
  rcases le_total t a with h|h
  · exact hs ξ hv hn _ ⟨ht,h⟩
  apply hf ξ hv hn w hw _ t h
  apply he.trans
  rw [mul_comm]
  exact (le_div_iff₀ hq).mp (min_le_left _ _)

theorem Window.small (ha : Window a b) {ξ : Curve 3} (hv : MomentFlow ξ)
    (h : diffusivity (ξ 0) k ≤ b) (ht : 0 < t) : ScaledD ξ t ≤ 4 := by
  have hn := (hv.normal 0 le_rfl).normalized
  apply ha.near ξ hv.toNormalizedWeak.toWeak hn (e k) (basis_r2 k) _ t ht
  rw [Thin.transverse_eq hn]
  simp only [vdot_basis_left,sq]
  have hh := mul_le_mul_of_nonneg_left h (order_pos h3).le
  rw [diffusivity,mul_div_cancel₀ _ (order_pos h3).ne'] at hh
  exact hh

#print axioms window_of_expansion
#print axioms Window.small

end Early

end Dual

end
end Landau.Sharp
