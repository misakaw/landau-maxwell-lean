module
public import Sharp.Turn29CenterPay
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096

namespace Dual
open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

namespace Turn

namespace Center
open Landau.Sharp.Dual.Turn.Frame
variable {d n : ℕ} {x z M p : Space d} {f : Scalar d} {i j k : Fin d}
  {ν : Curve d} {t s a b T r P : ℝ}

variable {H : ℝ → Space d} {B : ℝ}

/-- A centered bound for the whole transverse rotation term. It applies
to a point source. Only moment equations for polynomials are used. -/
theorem expenditure (h : Given H ν k z T B) (ht : 0 ≤ T)
    (hp : ∀ l, 0 < p l) (hP : ∀ l, p l ≤ P)
    (hf : Poly n f) (c : ℝ) :
    0 ≤ tax k p z P c B T + ∫ x, debit k p c f x ∂ν T := by
  have hq := order_pos h.dim
  have hP₀ := lt_of_lt_of_le (hp k) (hP k)
  have := h.prob T ht
  have hh := family_bound h ht p P (c/2) (f:=turns f) (fun a => hf.spin a.1 a.2)
  have hd := (h.law.integrable (debit_poly k p c hf) T ht).const_mul (P*order d)
  let L := P*((c/2)^2*Real.exp (-2*T)^2*pairs k (label p z))
  have hu := integral_mono (h.law.integrable (energy_poly k p z P c T hf) T ht)
    (hd.add (integrable_const L))
    (show ∀ x, _ from fun x => terminal_point h.dim hp hP k z x c T f)
  simp only [Pi.add_apply] at hu
  rw [integral_add hd (integrable_const L),integral_const,probReal_univ,one_smul,
    integral_const_mul] at hu
  apply le_of_mul_le_mul_left _ (mul_pos hP₀ hq)
  rw [mul_zero,mul_add,tax]
  have he : P*order d*((1/order d)*(c/2)^2*(Real.exp (-2*T)^2*pairs k (label p z) +
      P*T*(B+angular k z))) = T*((P*(c/2))^2*(B+angular k z)) + L := by
    unfold L
    field_simp
    ring
  rw [he]
  unfold total at hh
  linarith only [hu,hh]

#print axioms expenditure

end Center
end Turn
end Dual
end
end Landau.Sharp
