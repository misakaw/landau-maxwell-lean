module

public import NewBounds.Margin
public import NewBounds.BlendLimit
public import NewBounds.Relaxed
public import NewBounds.Main
public import NewBounds.Witness

@[expose] public section

namespace Landau.Velocity.Escape
open MeasureTheory Filter Topology Dynamics
open scoped ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {d : ℕ} {t : ℝ}

theorem family_limit (hd : 2 ≤ d) (inst : NeZero d) (ht : 0 < t)
    (φ : BoundedContinuousFunction (Space d) ℝ) :
    Tendsto (fun n => ∫ x, φ x ∂escapeMixture d hd inst n t)
      atTop (𝓝 (∫ x, φ x ∂escapeOrigin d hd inst 0 t)) := by
  have hη : Tendsto (fun n => escapeEta n) atTop (𝓝 0) := by
    simpa [escapeEta, regS, div_pow] using tendsto_regS.pow 2
  have hz : Tendsto (fun n => escapeEta n / 2) atTop (𝓝 0) := by
    simpa using hη.div_const 2
  refine blend_limit (A := escapeCloud d hd) (m := fun n i => escapeBranch d hd inst n i t)
    (fun n i => ((escape_branches d hd inst n) i).1.prob t ht.le) ?_ ?_ hz hz φ
  · intro n
    change escapeOrigin d hd inst n t = _
    rw [escape_origin_eq d hd inst n]
  · change Tendsto (fun n => 1 - escapeEta n) atTop (𝓝 1)
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub hη

/-- No attainment or tightness of the second moments is needed. -/
theorem axis_lower (hd : 2 ≤ d) (ht : 0 < t) :
    (1-escapeR d t)/(escapeS t-escapeEll d t) +
    order d*(1+escapeR d t/order d)/(escapeS t+escapeEll d t/order d)
    ≤ (JQHL.supremum d t).toReal + d := by
  let inst : NeZero d := ⟨by omega⟩
  have h := escape_origin_linearLaw d hd inst 0
  have hp := h.prob t ht.le
  rw [← axis_value hd inst ht]
  refine cramer (h.second t ht.le) (diagonal_pos hd inst ht) ?_
  exact fun _ hφ => relaxed (fun n => (escape_flow d hd inst n).1)
    ht (weights hd inst ht) (family_limit hd inst ht) hφ

theorem quantitative (hd : 2 ≤ d) (ht : 0 < t) :
    (d:ℝ) + margin d t ≤ scaledSupremum d t := by
  have he : 0 < Real.exp (2*t) - 1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
  rw [scale_value hd ht, scaledSupremum]
  exact mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr (axis_lower hd ht)) he.le

/-- Every positive observation time separates the unrestricted supremum
over smooth strictly positive data from the exact radial supremum. -/
theorem strict (hd : 2 ≤ d) (ht : 0 < t) :
    (d:ℝ) < scaledSupremum d t :=
  lt_of_lt_of_le (lt_add_of_pos_right _ (margin_pos hd ht)) (quantitative hd ht)

theorem two_sided (hd : 2 ≤ d) (ht : 0 < t) :
    0 < margin d t ∧ (d:ℝ) + margin d t ≤ scaledSupremum d t ∧
      scaledSupremum d t ≤ Improved.bound d :=
  ⟨margin_pos hd ht, quantitative hd ht, Improved.all_times hd ht⟩

/-- A single smooth positive, nonradial initial density of finite cost
beats *every* radial datum at the prescribed observation time. -/
theorem finite_separation (hd : 2 ≤ d) (ht : 0 < t) :
    let A := (d:ℝ) + margin d t / 2
    ∃ (n : ℕ) (f : ℝ → Space d → ℝ), JQHL.SmoothInitial f ∧
      closedD (f 0) ≤ n ∧
      ¬ (∀ v w, r2 v = r2 w → f 0 v = f 0 w) ∧
      Round.constrained d t ⊤ < ENNReal.ofReal (decayCap A t) ∧
      ENNReal.ofReal (decayCap A t) < closedD (f t) ∧
      ∀ B : ℝ≥0∞, n ≤ B → closedD (f t) ≤ capped d t B := by
  have hp := margin_pos hd ht
  exact beats_radial hd ht (lt_add_of_pos_right _ (half_pos hp))
    (lt_of_lt_of_le (by linarith only [hp]) (quantitative hd ht))

end
end Landau.Velocity.Escape
