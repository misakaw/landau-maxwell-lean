module
public import Sharp.ShiftFrame28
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
    {g l f : Ω → ℝ} {R P C : ℝ}

/-- A radius defined separately for each observed position. No lower
bound on the density uniform in that position is needed. -/
structure Radius (ρ : Measure Ω) (g l : Ω → ℝ) (P R : ℝ) : Prop where
  pos : 0 < P
  one : 1 ≤ R
  nonneg : ∀ w, 0 ≤ g w
  unit : ∀ w, 1 ≤ l w
  base : Mean ρ P g
  sixth : Mean ρ (P*R^6) (fun w => g w * (l w)^6)

theorem radius_exists (hp : 0 < P) (hg : ∀ w, 0 ≤ g w) (hl : ∀ w, 1 ≤ l w)
    (hm : Mean ρ P g) (h6 : Integrable (fun w => g w * (l w)^6) ρ) :
    ∃ R, Radius ρ g l P R := by
  let M := ∫ w, g w*(l w)^6 ∂ρ
  have hle : P ≤ M := by
    rw [← hm.value]
    exact integral_mono hm.integrable h6 (fun w => le_mul_of_one_le_right (hg w)
      (one_le_pow₀ (hl w)))
  have hd : 1 ≤ M/P := (one_le_div hp).mpr hle
  let R := (M/P) ^ ((↑(6:ℕ) : ℝ)⁻¹)
  have he : R^6 = M/P :=
    Real.rpow_inv_natCast_pow (zero_le_one.trans hd) (by decide)
  refine ⟨R,hp,Real.one_le_rpow hd (by positivity),hg,hl,hm,h6,?_⟩
  rw [he,mul_div_cancel₀ _ hp.ne']

theorem power_split {x : ℝ} (hx : 1 ≤ x) (hR : 1 ≤ R) {k : ℕ} (hk : k ≤ 6) :
    x^k ≤ R^k + R^k/R^6*x^6 := by
  have h₁ := zero_lt_one.trans_le hx
  have h₂ := zero_lt_one.trans_le hR
  rcases le_total x R with h|h
  · exact (pow_le_pow_left₀ h₁.le h _).trans (le_add_of_nonneg_right (by positivity))
  have he := pow_le_pow_right₀ ((one_le_div h₂).mpr h) hk
  rw [div_pow,div_pow,div_le_div_iff₀ (by positivity) (by positivity)] at he
  apply le_add_of_nonneg_of_le (by positivity)
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm (R^k)]
  exact he

theorem Radius.estimate (h : Radius ρ g l P R) {k : ℕ} (hk : k ≤ 6)
    (hC : 0 ≤ C) (hf : AEStronglyMeasurable f ρ)
    (hdom : ∀ w, |f w| ≤ C*(g w*(l w)^k)) :
    Integrable f ρ ∧ |∫ w, f w ∂ρ| ≤ 2*C*P*R^k := by
  have hm := ((h.base.scale (R^k)).add (h.sixth.scale (R^k/R^6))).scale C
  have hb : ∀ w, ‖f w‖ ≤ C*(R^k*g w+R^k/R^6*(g w*(l w)^6)) := by
    intro w
    rw [Real.norm_eq_abs]
    apply (hdom w).trans
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left (power_split (h.unit w) h.one hk)
        (h.nonneg w)).trans_eq (by ring)) hC
  refine ⟨hm.integrable.mono' hf (ae_of_all _ hb),?_⟩
  rw [← Real.norm_eq_abs]
  apply (norm_integral_le_of_norm_le hm.integrable (ae_of_all _ hb)).trans_eq
  rw [hm.value]
  have hp := zero_lt_one.trans_le h.one
  field_simp
  ring

#print axioms Radius.estimate

end Shift

end
end Landau.Sharp
