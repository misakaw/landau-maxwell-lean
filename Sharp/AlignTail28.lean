module
public import Sharp.AlignFlow28
public import Sharp.ShiftScale28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Align

open Landau.Dynamics Landau.Velocity.Atom

variable {P : Space d ≃L[ℝ] Space d} {j : Fin d} {x y w : Space d} {c z u v : ℝ}

def price (d : ℕ) (r : ℝ) := r/2 + d * Real.sqrt r

theorem price_mono (d : ℕ) : Monotone (price d) := by
  intro u v hv
  unfold price
  gcongr

theorem at_infinity (d : ℕ) (R h : ℝ) :
    Tendsto (fun a => price d (factor d R h / a^2)) atTop (𝓝 0) := by
  have hl : Tendsto (fun a : ℝ => factor d R h / a^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num))
  simpa only [price,zero_div,Real.sqrt_zero,mul_zero,add_zero] using
    (hl.div_const 2).add (hl.sqrt.const_mul (d:ℝ))

theorem outside (d : ℕ) (R : ℝ) {η : ℝ} (hh : 0 < h) (hη : 0 < η) :
    ∃ B : ℝ, 0 < B ∧ ∀ a : ℝ, B ≤ |a| →
      ∀ z ∈ Icc (0:ℝ) R, price d (factor d z h / a^2) < η := by
  obtain ⟨B,hB⟩ := eventually_atTop.1 ((at_infinity d R h).eventually (gt_mem_nhds hη))
  refine ⟨max B 1,zero_lt_one.trans_le (le_max_right _ _),fun a ha z hz => ?_⟩
  have hl := hB |a| ((le_max_left _ _).trans ha)
  rw [sq_abs] at hl
  apply lt_of_le_of_lt (price_mono d ?_) hl
  have hz₀ := hz.1
  have hz₁ := hz.2
  unfold factor
  gcongr

variable [NeZero d] (E : Experiment d)

/-- Only the dimensionless ratio of the coupling cost to the smoothing
variance enters entropy comparison. For fixed shifts this ratio goes to
zero as the axial label tends to either infinity. -/
theorem normalized_cost (hd : 2 ≤ d) (hs : Standard μ) (hw : w j = 0)
    (hW : r2 w ≤ 1) (ht : 0 < t) (ht' : t ≤ 1/2) (ha : a ≠ 0) (z h : ℝ) :
    let P := turn j w hw (angle t a h)
    let X := point E μ t (a • e j + (Real.sqrt t*z) • w)
    let Y := coupled E P μ t (a • e j + (Real.sqrt t*(z+h)) • w)
    (∫ p, r2 (Y p-P (X p)) ∂E.P) / bandClock d 0 t ≤ factor d z h/a^2 := by
  intro P X Y
  rw [div_le_iff₀ (bandClock_pos_of_pos hd le_rfl zero_le_one ht),mul_comm]
  refine (aligned_bound E hd hs hw hW ht.le ha z h).trans ?_
  exact mul_le_mul_of_nonneg_right (Shift.noise_floor hd ht ht') (by unfold factor; positivity)

#print axioms normalized_cost
#print axioms outside

end Align

end
end Landau.Sharp
