module
public import Sharp.Target

@[expose] public section
namespace Landau.Sharp
open Landau.Paper Landau.Paper.TwoBeamAudit Landau.Velocity
open MeasureTheory Set
open scoped ENNReal
noncomputable section
set_option autoImplicit false
variable {d : ℕ} {f : ℝ → V d → ℝ} {t : ℝ}

def scale (t : ℝ) := 1 - Real.exp (-2*t)

theorem scale_range (ht : 0 < t) : 0 < scale t ∧ scale t < 1 := by
  have hn : -2*t < 0 := by linarith
  unfold scale
  exact ⟨sub_pos.mpr (Real.exp_lt_one_iff.mpr hn), sub_lt_self _ (Real.exp_pos _)⟩

theorem scale_ratio (t : ℝ) : scale t / (1 - scale t) = Real.exp (2*t) - 1 := by
  unfold scale
  rw [sub_sub_cancel, neg_mul, Real.exp_neg, div_eq_mul_inv, inv_inv,
    sub_mul, one_mul, inv_mul_cancel₀ (Real.exp_pos _).ne']

def value (f : ℝ → V d → ℝ) (t : ℝ) :=
  scale t / (1 - scale t) * ((Paper.fisher (f t)).toReal - (d:ℝ))

/-- The time slice and its Fisher information are finite under the original hypotheses. -/
theorem finite_split (hd : 2 ≤ d) (hf : testData f) (ht : 0 < t) :
    Paper.production (f t) ≠ ⊤ ∧ Paper.fisher (f t) ≠ ⊤ ∧
    (Paper.fisher (f t)).toReal - (d:ℝ) = (Paper.production (f t)).toReal := by
  have h := (same_class hd).mp hf
  have hm : (∫ v, f t v) = 1 := (h.toSolution.mass_eq ht.le).trans h.unit
  have hp := Paper.positive_time hd hf.1 zero_lt_one h.unit ht
  have he := Paper.energy_split hd (hf.1.slices t ht.le)
  rw [hm, one_pow, mul_one, ENNReal.ofReal_natCast] at he
  refine ⟨hp, ?_, ?_⟩
  · rw [he]
    exact ENNReal.add_ne_top.mpr ⟨hp, ENNReal.natCast_ne_top _⟩
  rw [he, ENNReal.toReal_add hp (ENNReal.natCast_ne_top _), ENNReal.toReal_natCast,
    add_sub_cancel_right]

theorem value_eq (hd : 2 ≤ d) (hf : testData f) (ht : 0 < t) :
    value f t = (ENNReal.ofReal (Real.exp (2*t)-1) * Paper.production (f t)).toReal := by
  have hp := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by linarith : 0 < 2*t))
  rw [value, scale_ratio, (finite_split hd hf ht).2.2,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hp.le]

theorem value_iff (hd : 2 ≤ d) :
    Twin.bestConstant d = (d:ℝ)+1 ↔
      ∀ (g : ℝ → V d → ℝ), testData g → ∀ τ : ℝ, 0 < τ → value g τ ≤ (d:ℝ)+1 := by
  rw [real_iff hd, Cap]
  refine forall_congr' fun g => forall_congr' fun hg => forall_congr' fun τ =>
    forall_congr' fun hτ => ?_
  have hp := (finite_split hd hg hτ).1
  have hb : (d : ℝ≥0∞) + 1 ≠ ⊤ := by finiteness
  rw [value_eq hd hg hτ, ← ENNReal.toReal_le_toReal
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hp) hb, ENNReal.toReal_add
    (ENNReal.natCast_ne_top _) ENNReal.one_ne_top, ENNReal.toReal_natCast, ENNReal.toReal_one]

#print axioms value_iff
end
end Landau.Sharp
