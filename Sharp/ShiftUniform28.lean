module
public import Sharp.ShiftModel28
public import Sharp.ShiftTail28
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


variable {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} [IsProbabilityMeasure ρ]
    {Y V : Ω → Space d} {q : ℝ}

/-- Integrate in the observed variable before estimating the averages
over records. The estimate is independent of the center and of q. -/
theorem Model.env_bound (h : Model ρ q Y V) (z : ℝ) :
    Integrable (Function.uncurry (envelope q Y V z)) (volume.prod ρ) ∧
    Integrable (fun x => ∫ w, envelope q Y V z x w ∂ρ) ∧
    (∫ x, ∫ w, envelope q Y V z x w ∂ρ) ≤
      (39304*(2:ℝ)^d) * (1+moment6 ρ V) := by
  let K := 39304*(2:ℝ)^d
  have hi := ((integrable_const (μ := ρ) (1:ℝ)).add h.moment_int).const_mul K
  have he : (∫ w, K*(1+(r2 (V w))^3) ∂ρ) = K*(1+moment6 ρ V) := by
    rw [integral_const_mul,integral_add (integrable_const _) h.moment_int]
    simp [moment6]
  have hb (w : Ω) : Integrable (fun x => envelope q Y V z x w) ∧
      (∫ x, envelope q Y V z x w) ≤ K*(1+(r2 (V w))^3) := by
    simp only [envelope,sixthK,ray_eq h.pos]
    exact weight_size_six_integral_bound q h.pos (Shift.place q Y V z w) (V w)
  obtain ⟨hj,hk,hl⟩ := spatial_envelope (h.env_meas z) (h.env_nonneg z) hi hb
  exact ⟨hj,hk,hl.trans_eq he⟩

theorem Model.component_under (h : Model ρ q Y V) (i : Fin d) (z : ℝ) (x : Space d)
    (hi : Integrable (envelope q Y V z x) ρ) :
    Jet.Under (component ρ q Y V i z x)
      (1536 * (∫ w, envelope q Y V z x w ∂ρ)) :=
  response_under h.pos (h.ray z x) h.velocity hi i

theorem Model.integrated_under (h : Model ρ q Y V) (i : Fin d) (z : ℝ) :
    Jet.Under (integrated ρ q Y V i z)
      (1536 * ((39304*(2:ℝ)^d)*(1+moment6 ρ V))) := by
  obtain ⟨hj,hk,hl⟩ := h.env_bound z
  have hs : ∀ᵐ x ∂volume, Jet.Under (component ρ q Y V i z x)
      (1536 * (∫ w, envelope q Y V z x w ∂ρ)) := by
    filter_upwards [hj.prod_right_ae] with x hx
    exact h.component_under i z x hx
  refine (Jet.Under.mean (hk.const_mul 1536) hs).mono ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hl (by norm_num)

#print axioms Model.integrated_under

end Shift

end
end Landau.Sharp
