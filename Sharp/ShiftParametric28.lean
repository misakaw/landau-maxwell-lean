module
public import Sharp.ShiftRegular28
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


variable {Ω : Type*} [MeasurableSpace Ω] {F : Ω → ℝ → ℝ} {ρ : Measure Ω}

theorem parameter_meas (hm : ∀ z, Measurable (fun x => F x z))
    (hd : ∀ x, DifferentiableAt ℝ (F x) s) :
    Measurable (fun x => deriv (F x) s) := by
  have h (u : ℝ) : Measurable (fun x => u⁻¹ • (F x (s+u)-F x s)) :=
    (measurable_const (a := u⁻¹)).smul ((hm (s+u)).sub (hm s))
  apply measurable_of_tendsto_metrizable' (𝓝[≠] (0:ℝ)) h
  rw [tendsto_pi_nhds]
  intro x
  exact (hd x).hasDerivAt.tendsto_slope_zero

theorem parameter_integral {W : Ω → ℝ} (hs : 0 < s)
    (hm : ∀ z, Measurable (fun x => F x z))
    (hi : Integrable (fun x => F x s) ρ) (hw : Integrable W ρ) (hw₀ : ∀ x, 0 ≤ W x)
    (hd : ∀ x, ∀ z, 0 ≤ z →
      DifferentiableAt ℝ (F x) z ∧ |deriv (F x) z| ≤ z * W x) :
    Integrable (fun x => deriv (F x) s) ρ ∧
    HasDerivAt (fun z => ∫ x, F x z ∂ρ) (∫ x, deriv (F x) s ∂ρ) s := by
  have hn := Ioo_mem_nhds hs (lt_add_one s)
  exact hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun z x => F x z) (F' := fun z x => deriv (F x) z)
    (bound := fun x => (s+1)*W x) hn
    (Eventually.of_forall fun z => (hm z).aestronglyMeasurable)
    hi (parameter_meas hm (fun x => (hd x s hs.le).1)).aestronglyMeasurable
    (ae_of_all _ fun x z hz => (Real.norm_eq_abs _).trans_le
      ((hd x z hz.1.le).2.trans (mul_le_mul_of_nonneg_right hz.2.le (hw₀ x))))
    (hw.const_mul _) (ae_of_all _ fun x z hz => (hd x z hz.1.le).1.hasDerivAt)

#print axioms parameter_integral

end Shift

end
end Landau.Sharp
