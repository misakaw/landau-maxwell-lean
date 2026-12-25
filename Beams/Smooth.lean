module

public import Landau.TwoBeams
public import Landau.SmoothDatum
public import Landau.JQHLSharpness

@[expose] public section

/-! The normalized Gaussian regularization of a pair of opposite beams.
The same smoothing parameters are used throughout each trajectory. -/

namespace Landau.Velocity.Twin
open MeasureTheory Atom.Beams
open scoped ENNReal
noncomputable section
set_option autoImplicit false

variable {d : ℕ} {ν : Curve d} {r s t : ℝ}

/-- The Gaussian kernel in this library takes the variance as its second
parameter. The contraction of each beam center preserves total energy. -/
theorem beam_rescaling {h : ℝ} (hh : 0 < h) (h1 : h < 1) :
    Rescaling (Real.sqrt (1-h^2)) (h^2) := by
  have hp : 0 < 1-h^2 := by nlinarith
  refine ⟨Real.sqrt_pos.mpr hp, by positivity, ?_⟩
  rw [Real.sq_sqrt hp.le, sub_add_cancel]

/-- Exact density of the smoothed pair at the initial time. -/
theorem beam_initial (i : Fin d) (he : ν 0 = (pair i).start) (r s : ℝ) (x : Space d) :
    flowDensity ν r s 0 x =
      (1/2 : ℝ) * (gauss s (x - r • tip i) + gauss s (x + r • tip i)) := by
  rw [flowDensity, he, mix, integral_pair]
  simp only [kernel, smul_neg, sub_neg_eq_add, mul_add]

/-- The centers in the paper are at plus and minus sqrt(d (1-h^2)) e_i. -/
theorem beam_initial_width (i : Fin d) (he : ν 0 = (pair i).start)
    {h : ℝ} (hh : 0 < h) (h1 : h < 1) (x : Space d) :
    flowDensity ν (Real.sqrt (1-h^2)) (h^2) 0 x =
      (1/2 : ℝ) * (gauss (h^2) (x - Real.sqrt ((d:ℝ)*(1-h^2)) • e i) +
                   gauss (h^2) (x + Real.sqrt ((d:ℝ)*(1-h^2)) • e i)) := by
  have hp : 0 < 1-h^2 := by nlinarith
  rw [beam_initial i he, tip, smul_smul, mul_comm (d:ℝ), Real.sqrt_mul hp.le]

/-- In particular this very path, including its pointwise initial density,
is an admissible competitor for the supremum. -/
theorem flow_smooth (h : MomentFlow ν) (hr : Rescaling r s) :
    JQHL.SmoothInitial (flowDensity ν r s) := by
  have hf := h.smoothDatum hr
  have hd := hf.toDensitySolution
  have hz := hd.slices 0 le_rfl
  refine ⟨hd.initialValue ?_, hf.smooth, hf.pos, ?_, ?_, ?_⟩
  · intro z hz'
    have := (h.normal z hz').prob
    exact (smooth_mix r (ν z) hr.2.1).continuous
  · rw [← hz.mass_eq]
    exact hf.unit
  · intro i
    rw [← hz.integral_formula (fun x => x i)]
    exact hf.centered i
  rw [← hz.integral_formula]
  exact hf.trace

theorem flow_closed (h : MomentFlow ν) (hr : Rescaling r s) (ht : 0 ≤ t) :
    closedD (flowDensity ν r s t) = ENNReal.ofReal (smoothedProduction (ν t) r s) := by
  have hs := h.normal t ht
  exact hs.closedD_mix h.dim hr (hs.prepared_mix r hr.2.1)

theorem flow_le (h : MomentFlow ν) (hr : Rescaling r s) (ht : 0 < t) :
    ENNReal.ofReal (smoothedProduction (ν t) r s) ≤ JQHL.supremum d t := by
  rw [← flow_closed h hr ht.le]
  exact le_iSup_of_le _ (le_iSup_of_le (flow_smooth h hr) le_rfl)

end
end Landau.Velocity.Twin
