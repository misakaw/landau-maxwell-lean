module

public import SemanticAudit.Examples
public import SemanticAudit.Interfaces

@[expose] public section

/-! For a given normalized path the same sequence of normalized, smooth
positive solutions approximates its closed dissipation at every fixed time,
including t = 0 and an infinite endpoint value. -/

namespace Article
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

open Landau

variable {d : ℕ} {f : ℝ → V d → ℝ} {f₀ : V d → ℝ} {s t m : ℝ}

/-- No decay assumption. Gaussian smoothing commutes with this normalized
evolution, and recovery of the two endpoint costs is in the extended reals. -/
theorem Weak.approximate (hw : Weak f f₀) (hd : 2 ≤ d) (hn : Normalized f₀) :
    ∃ g : ℕ → ℝ → V d → ℝ,
      (∀ n, Weak (g n) (g n 0) ∧ Normalized (g n 0) ∧
        ∀ u : ℝ, 0 ≤ u → ContDiff ℝ ∞ (g n u) ∧ (∀ x, 0 < g n u x) ∧ Dcl (g n u) ≠ ⊤) ∧
      ∀ u : ℝ, 0 ≤ u → Tendsto (fun n => Dcl (g n u)) atTop (𝓝 (Dcl (f u))) := by
  have hi := (Paper.solution_iff hd).mp (weak_iff.mp hw)
  have hm : 0 < mass f₀ := hn.1.symm ▸ zero_lt_one
  let v := Velocity.JQHL.positivePart f
  have hv : Velocity.DensitySolution v :=
    hi.toSolution.asDensity (by rw [integral_congr_ae hw.initial]; exact hm)
  have hs : Velocity.Standard (Velocity.densityPath v 0) := by
    rw [Velocity.densityPath,show v 0 = Velocity.JQHL.rep (f 0) from rfl,
      Velocity.JQHL.rep_measure,Velocity.densityMeasure_congr hw.initial]
    exact (normalized_iff hw.input).mp hn
  let ν := Velocity.densityPath v
  have h := hv.weakEq.momentFlow hs
  let g := fun n => Velocity.flowDensity ν (Velocity.regR n) (Velocity.regS n)
  have hreg (n : ℕ) (u : ℝ) (hu : 0 ≤ u) :
      ContDiff ℝ ∞ (g n u) ∧ (∀ x, 0 < g n u x) := by
    let _ : IsProbabilityMeasure (ν u) := (h.normal u hu).prob
    have hp := (Velocity.rescaling_reg n).2.1
    exact ⟨Velocity.smooth_mix _ (ν u) hp,fun x => Velocity.mix_pos x _ (ν u) hp⟩
  have hweak (n : ℕ) : Weak (g n) (g n 0) := by
    have hden := (h.smoothDatum (Velocity.rescaling_reg n)).toDensitySolution
    have hj := hden.initialValue (fun u hu => (hreg n u hu).1.continuous)
    exact weak_iff.mpr ((Paper.solution_iff hd).mpr hj)
  refine ⟨g, ?_, ?_⟩
  · intro n
    have hr := Velocity.rescaling_reg n
    refine ⟨hweak n,(normalized_iff (hweak n).input).mpr (h.smoothed_standard hr 0 le_rfl),?_⟩
    intro u hu
    refine ⟨(hreg n u hu).1,(hreg n u hu).2,?_⟩
    rw [Dcl_eq_closed ((hweak n).slices _ hu)]
    exact ((h.normal u hu).closedD_mix hd hr
      ((h.normal u hu).prepared_mix _ hr.2.1)).trans_ne ENNReal.ofReal_ne_top
  intro u hu
  have he : Dcl (f u) = Velocity.closedD (v u) :=
    (Dcl_eq_closed (hw.slices u hu)).trans (Velocity.closedD_congr (hi.slices u hu).ae.symm)
  rw [he]
  have hl := (hv.slices u hu).closedD_limit (h.normal u hu) hd
  exact hl.congr' (Eventually.of_forall fun n => (Dcl_eq_closed ((hweak n).slices _ hu)).symm)

end
end Article
