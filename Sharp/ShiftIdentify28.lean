module
public import Sharp.ShiftMarginal28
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

omit [MeasurableSpace Ω] in
theorem weight_eq (hq : 0 < q) (Y V : Ω → Space d) (z : ℝ) (x : Space d) (w : Ω) :
    weightK q (ray q Y V z x w) = kernel 1 (q^2) x (place q Y V z w) := by
  rw [weightK,ray_scaled hq,kernel,one_smul]

theorem Model.mass_eq (h : Model ρ q Y V) (z : ℝ) (x : Space d) :
    (observe ρ q (Shift.ray q Y V z x) V .density).val =
      mix (centers ρ q Y V z) 1 (q^2) x := by
  have := h.centers_prob z
  have hm : Mean (centers ρ q Y V z) (mix (centers ρ q Y V z) 1 (q^2) x)
      (kernel 1 (q^2) x) :=
    ⟨integrable_kernel_right x 1 _ (sq_pos_of_pos h.pos),rfl⟩
  change (∫ w, weightK q (Shift.ray q Y V z x w) ∂ρ) = _
  simp_rw [weight_eq h.pos]
  exact (hm.preserving (h.centers_preserving z)).value

theorem Model.score_eq (h : Model ρ q Y V) (i : Fin d) (z : ℝ) (x : Space d) :
    (observe ρ q (Shift.ray q Y V z x) V (.score i)).val =
      q*(mix (centers ρ q Y V z) 1 (q^2) x * D i (field ρ q Y V z) x) := by
  have := h.centers_prob z
  have hm := ((score_conditional i (centers ρ q Y V z) 1 (sq_pos_of_pos h.pos) x).preserving
    (h.centers_preserving z)).scale q
  change (∫ w, (-(Shift.ray q Y V z x w i))*weightK q (Shift.ray q Y V z x w) ∂ρ) = _
  refine Eq.trans ?_ hm.value
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  dsimp only [Function.comp_apply,normalScore]
  rw [weight_eq h.pos,ray_eq h.pos,one_smul,Pi.smul_apply,smul_eq_mul]
  have hq := h.pos.ne'
  field_simp

theorem Model.component_eq (h : Model ρ q Y V) (i : Fin d) (z : ℝ) (x : Space d) :
    (component ρ q Y V i z x).val =
      (∫ w, kernel 1 (q^2) x (Shift.place q Y V z w)*(q*V w i) ∂ρ) *
        D i (field ρ q Y V z) x := by
  have := h.centers_prob z
  have hp := (mix_pos x 1 (centers ρ q Y V z) (sq_pos_of_pos h.pos)).ne'
  change (observe ρ q (Shift.ray q Y V z x) V (.speed i)).val *
    (observe ρ q (Shift.ray q Y V z x) V (.score i)).val /
    (observe ρ q (Shift.ray q Y V z x) V .density).val = _
  rw [h.score_eq,h.mass_eq]
  have he : (∫ w, kernel 1 (q^2) x (Shift.place q Y V z w)*(q*V w i) ∂ρ) =
      q*(observe ρ q (Shift.ray q Y V z x) V (.speed i)).val := by
    change _ = q * ∫ w, V w i * weightK q (Shift.ray q Y V z x w) ∂ρ
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    dsimp only
    rw [weight_eq h.pos]
    ring
  rw [he]
  field_simp

#print axioms Model.component_eq

end Shift

end
end Landau.Sharp
