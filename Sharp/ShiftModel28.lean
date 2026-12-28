module
public import Sharp.ShiftEnvelope28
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


variable {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}
    {Y V : Ω → Space d} {q : ℝ}

/-- At a fixed physical time the displacement may be bounded by a
time-dependent number. Only its sixth moment will enter the final estimates. -/
structure Model (ρ : Measure Ω) (q : ℝ) (Y V : Ω → Space d) : Prop where
  pos : 0 < q
  center : Measurable Y
  velocity : Measurable V
  bounded : ∃ b : ℝ, 0 ≤ b ∧ ∀ᵐ w ∂ρ, r2 (V w) ≤ b

def moment6 (ρ : Measure Ω) (V : Ω → Space d) := ∫ w, (r2 (V w))^3 ∂ρ
def envelope (q : ℝ) (Y V : Ω → Space d) (z : ℝ) (x : Space d) (w : Ω) :=
  sixthK q (ray q Y V z x w) (V w)

def component (ρ : Measure Ω) (q : ℝ) (Y V : Ω → Space d)
    (i : Fin d) (z : ℝ) (x : Space d) := response ρ q (ray q Y V z x) V i

def integrated (ρ : Measure Ω) (q : ℝ) (Y V : Ω → Space d)
    (i : Fin d) (z : ℝ) := Jet.mean volume (component ρ q Y V i z)

theorem Model.place (h : Model ρ q Y V) (z : ℝ) :
    Measurable (Shift.place q Y V z) := place_meas h.center h.velocity _ _

theorem Model.ray (h : Model ρ q Y V) (z : ℝ) (x : Space d) :
    Measurable (Shift.ray q Y V z x) :=
  (ray_meas h.center h.velocity q z).comp (measurable_const.prodMk measurable_id)

theorem Model.env_meas (h : Model ρ q Y V) (z : ℝ) :
    Measurable (Function.uncurry (envelope q Y V z)) :=
  sixth_meas q (ray_meas h.center h.velocity q z) (h.velocity.comp measurable_snd)

theorem Model.env_nonneg (h : Model ρ q Y V) (z : ℝ) (x : Space d) (w : Ω) :
    0 ≤ envelope q Y V z x w :=
  mul_nonneg (weight_pos _ h.pos).le (pow_nonneg (zero_le_one.trans (size_ge _ _)) _)

theorem Model.moment_int [IsProbabilityMeasure ρ] (h : Model ρ q Y V) :
    Integrable (fun w => (r2 (V w))^3) ρ := by
  obtain ⟨b,_,hb'⟩ := h.bounded
  have hv := h.velocity
  have hm : Measurable (fun w => (r2 (V w))^3) := by unfold r2; fun_prop
  refine (integrable_const (μ := ρ) (b^3)).mono' hm.aestronglyMeasurable ?_
  filter_upwards [hb'] with w hw
  rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (r2_nonneg _) _)]
  exact pow_le_pow_left₀ (r2_nonneg _) hw _

theorem Model.component_meas [IsProbabilityMeasure ρ] (h : Model ρ q Y V) (i : Fin d) (z : ℝ) :
    Jet.Meas (component ρ q Y V i z) :=
  response_meas (n := Shift.ray q Y V z) (ray_meas h.center h.velocity q z) h.velocity i q

omit [MeasurableSpace Ω] in
theorem move_step (q : ℝ) (Y V : Ω → Space d) (x : Space d) (w : Ω) (z : ℝ) :
    ray q Y V z x w = move (q⁻¹ • (x-Y w)) (V w) z := rfl

#print axioms Model.component_meas

end Shift

end
end Landau.Sharp
