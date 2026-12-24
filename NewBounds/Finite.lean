module

public import NewBounds.Profile
public import Landau.SupremumResult
public import Landau.Results

@[expose] public section

namespace Landau.Velocity.Escape
open MeasureTheory Filter Topology Dynamics
open scoped ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {d : ℕ} {t : ℝ}

/-- Smooth initial data with a prescribed bound on the initial production. -/
def capped (d : ℕ) (t : ℝ) (B : ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ (f : ℝ → Space d → ℝ) (_ : JQHL.SmoothInitial f)
    (_ : closedD (f 0) ≤ B), closedD (f t)

theorem capped_mono (d : ℕ) (t : ℝ) : Monotone (capped d t) := by
  intro B E h
  exact iSup_le fun f => iSup_le fun hf => iSup_le fun hb =>
    le_iSup_of_le f (le_iSup_of_le hf (le_iSup_of_le (hb.trans h) le_rfl))

theorem joint_le (ht : 0 ≤ t) {g : ℝ → Space d → ℝ} (hg : SmoothDatum g)
    {B : ℝ≥0∞} (hB : closedD (g 0) ≤ B) :
    closedD (g t) ≤ capped d t B := by
  have he := (hg.slices _ le_rfl).ballDensity_eq
    (ν := densityPath g) rfl le_rfl hg.smooth.continuous
  have hj := (JQHL.joint_version hg.toDensitySolution).2 t ht
  rw [← closedD_congr hj]
  exact le_iSup_of_le _ (le_iSup_of_le (JQHL.from_smooth hg)
    (le_iSup_of_le (show closedD (ballDensity (densityPath g) 0) ≤ B by rw [he]; exact hB)
      le_rfl))

/-- An increasing sequence of finite caps exhausts the unconstrained
supremum, including at time zero. No uniform regularity of the data is used. -/
theorem exhaust (hd : 2 ≤ d) (ht : 0 ≤ t) :
    (⨆ n : ℕ, capped d t n) = JQHL.supremum d t := by
  apply le_antisymm
  · exact iSup_le fun _ => iSup_le fun f => iSup_le fun hf => iSup_le fun _ =>
      le_iSup_of_le f (le_iSup_of_le hf le_rfl)
  rw [JQHL.supremum_eq d ht]
  refine iSup_le fun f => iSup_le fun hf => ?_
  obtain ⟨P,hg,h₀⟩ := hf.toDensitySolution.normalize
  let g := P.densityFlow (initialMass f)⁻¹ f
  have he : closedD (g t) = closedD (f t) := by
    have h := hf.toDensitySolution.at_scaled_time P ht
    simpa [g,hf.unit] using h
  have hw := hg.weakEq.momentFlow h₀
  rw [← he]
  apply le_of_tendsto ((hg.slices t ht).closedD_limit (hw.normal t ht) hd)
  refine Eventually.of_forall fun n => ?_
  have hr := rescaling_reg n
  have hh := hw.smoothDatum hr
  have hi : closedD (flowDensity (densityPath g) (regR n) (regS n) 0) ≠ ⊤ := by
    have := h₀.prob
    rw [flowDensity, h₀.closedD_mix hd hr (h₀.prepared_mix _ hr.2.1)]
    exact ENNReal.ofReal_ne_top
  obtain ⟨m,hm⟩ := ENNReal.exists_nat_gt hi
  exact le_iSup_of_le m (joint_le ht hh hm.le)

theorem capped_limit (hd : 2 ≤ d) (ht : 0 ≤ t) :
    Tendsto (fun n : ℕ => capped d t n) atTop (𝓝 (JQHL.supremum d t)) := by
  rw [← exhaust hd ht]
  exact tendsto_atTop_iSup (fun i j h => capped_mono d t (Nat.cast_le.mpr h))

end
end Landau.Velocity.Escape
