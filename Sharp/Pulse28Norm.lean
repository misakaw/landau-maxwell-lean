module
public import Sharp.Pulse28Rate
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Pulse

open Landau.Dynamics Landau.Velocity.Atom AngleLaw28

variable {p z x y u δ τ R : ℝ} {k X : Space 2}

theorem damp_nonpos (ht : 0 ≤ τ) (ha : 0 ≤ a) : damp τ a ≤ 0 :=
  neg_nonpos.mpr (mul_nonneg (mul_nonneg ht (average_range ht).1) ha)

theorem norm_damp (ht : 0 ≤ τ) (ha : 0 ≤ a) : |diffDamp τ a| ≤ a := by
  have hv := average_range ht
  have hd := decay_range (damp_nonpos ht ha)
  rw [diffDamp,abs_mul,abs_neg,abs_of_nonneg (mul_nonneg hv.1 ha),abs_of_nonneg hd.1]
  exact (mul_le_of_le_one_right (mul_nonneg hv.1 ha) hd.2).trans
    (mul_le_of_le_one_left ha hv.2)

theorem norm_turn (ht : 0 ≤ τ) (p : ℝ) : ‖diffTurn τ p‖ ≤ 2*|p| := by
  have hv := average_range ht
  rw [diffTurn,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_neg,abs_mul,
    abs_of_nonneg (mul_nonneg (by norm_num) hv.1)]
  exact (mul_le_of_le_one_right (by have := hv.1; positivity) (spin_bound _)).trans
    (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by norm_num) hv.2) (abs_nonneg _))

theorem norm_angle (ht : 0 ≤ τ) (z : ℝ) : |diffAngle τ z| ≤ z^2 := by
  have hv := speed_range ht
  have ha := average_range ht
  have hs := Real.abs_sinc_le_one (angle τ z/2)
  have h₁ := mul_nonneg (sq_nonneg (speed τ)) ha.1
  rw [diffAngle,abs_mul,abs_neg,abs_of_nonneg (mul_nonneg h₁ (sq_nonneg _)),abs_pow]
  apply (mul_le_of_le_one_right (mul_nonneg h₁ (sq_nonneg z))
    (pow_le_one₀ (abs_nonneg _) hs)).trans
  exact mul_le_of_le_one_left (sq_nonneg _)
    ((mul_le_of_le_one_right (sq_nonneg _) ha.2).trans (pow_le_one₀ hv.1.le hv.2))

theorem rate_bound (ht : 0 ≤ τ) (ha : 0 ≤ a) (p z : ℝ) :
    ‖rate τ a p z‖ ≤ a+(2*|p|+z^2) := by
  unfold rate
  apply (norm_add_le _ _).trans
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]
  refine add_le_add (norm_damp ht ha)
    ((mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr (damp_nonpos ht ha))).trans ?_)
  apply (norm_add_le _ _).trans
  rw [norm_mul,wave_norm,one_mul,Complex.norm_real,Real.norm_eq_abs]
  exact add_le_add (norm_turn ht _) (norm_angle ht _)

#print axioms rate_bound

attribute [local fun_prop] cont_decay cont_spin wave_cont Real.continuous_sinc

theorem rate_cont {E : Type*} [TopologicalSpace E] {τ A P Z : E → ℝ}
    (ht : Continuous τ) (ha : Continuous A) (hp : Continuous P) (hz : Continuous Z) :
    Continuous (fun X => rate (τ X) (A X) (P X) (Z X)) := by
  unfold rate diffDamp diffTurn diffAngle damp turn angle speed average
  fun_prop

#print axioms rate_cont

end Pulse

end
end Landau.Sharp
