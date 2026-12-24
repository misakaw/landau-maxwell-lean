module

public import Landau.BallContinuity
public import Landau.Supremum

@[expose] public section

/-! Sharpness and the supremum over the full density-solution class.
The supremum over measure paths with densities equals the supremum
over jointly measurable density solutions, at every nonnegative time. -/

namespace Landau.Velocity.JQHL
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000

variable {d : ℕ} {ρ σ : Space d → ℝ} {f : ℝ → Space d → ℝ}

variable {t : ℝ}

structure SmoothInitial (f : ℝ → Space d → ℝ) : Prop extends InitialValue f (f 0) where
  smooth : ContDiff ℝ ∞ (f 0)
  pos : ∀ x, 0 < f 0 x
  unit : (∫ x, f 0 x) = 1
  centered : ∀ i, (∫ x, f 0 x * x i) = 0
  energy : (∫ x, f 0 x * r2 x) = d

def supremum (d : ℕ) (t : ℝ) : ℝ≥0∞ :=
  ⨆ (f : ℝ → Space d → ℝ) (_ : SmoothInitial f), closedD (f t)

theorem SmoothInitial.datum (h : SmoothInitial f) : SmoothDatum (positivePart f) := by
  have he : positivePart f 0 = f 0 := funext fun v => max_eq_left (h.pos v).le
  have hp : 0 < ∫ x, f 0 x := h.unit.symm ▸ zero_lt_one
  have hs := h.slices 0 le_rfl
  refine ⟨h.asDensity hp,he.symm ▸ h.smooth,by rw [he]; exact h.pos,?_,?_,?_⟩
  · rw [initialMass,he,hs.mass_eq,h.unit]
  · intro i
    rw [firstMoment,he,hs.integral,h.centered]
  rw [he,hs.integral,h.energy]

theorem from_smooth (h : SmoothDatum f) : SmoothInitial (ballDensity (densityPath f)) := by
  have hh := h.toDensitySolution
  obtain ⟨hw,_⟩ := joint_version hh
  have he : ballDensity (densityPath f) 0 = f 0 :=
    (hh.slices 0 le_rfl).ballDensity_eq rfl le_rfl h.smooth.continuous
  have hs := hh.slices 0 le_rfl
  refine ⟨⟨hw.toSolution,.rfl,hw.joint⟩,?_,?_,?_,?_,?_⟩
  · rw [he]
    exact h.smooth
  · rw [he]
    exact h.pos
  · rw [he,← hs.mass_eq]
    exact h.unit
  · intro i
    rw [he,← hs.integral_formula (fun x => x i)]
    exact h.centered i
  rw [he,← hs.integral_formula]
  exact h.trace

theorem supremum_eq (d : ℕ) (ht : 0 ≤ t) : supremum d t = supremumD d t := by
  apply le_antisymm
  · refine iSup_le fun f => iSup_le fun hf => ?_
    rw [← closedD_congr (hf.slices t ht).ae]
    exact hf.datum.le_sup t
  refine iSup_le fun f => iSup_le fun hf => ?_
  rw [← closedD_congr ((joint_version hf.toDensitySolution).2 t ht)]
  exact le_iSup_of_le _ (le_iSup_of_le (from_smooth hf) le_rfl)

theorem sharp_exponent {m r : ℝ} (hd : 2 ≤ d) (hm : 0 < m) (hr : 2*m < r) (B : ℝ) :
    ∃ (f : ℝ → Space d → ℝ) (t : ℝ), 0 < t ∧ InitialValue f (f 0) ∧ SmoothRadial f ∧
      (∫ v, f 0 v) = m ∧ 0 < closedD (f 0) ∧
      ENNReal.ofReal (B * Real.exp (-r*t)) * closedD (f 0) < closedD (f t) := by
  obtain ⟨f,t,ht,h,hr',hm',hp,hu⟩ := Velocity.sharp_exponent hd hm hr B
  exact ⟨f,t,ht,h.initialValue (fun _ hu => (hr'.smooth _ hu).continuous),hr',
    (h.slices _ le_rfl).mass_eq.symm.trans hm',hp,hu⟩

end
end Landau.Velocity.JQHL
