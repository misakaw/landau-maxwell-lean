module

public import Sharp.OffsetBound

@[expose] public section
namespace Landau.Paper
open MeasureTheory Set Landau.Velocity Landau.Sharp
open scoped ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {d : ℕ} {f : ℝ → V d → ℝ} {f₀ : V d → ℝ} {m s t : ℝ}

/-- The normalized offset cap transfers to arbitrary physical mass and any
later observation interval, without a bound on the initial dissipation. -/
theorem offset_physical (hd : 2 ≤ d) (h : Solution f f₀) (hm : 0 < m)
    (hmass : (∫ v, f₀ v) = m) (hs : 0 ≤ s) (hst : s < t) :
    scaled m (f t) ≤ ENNReal.ofReal
      (((d:ℝ)+offsetRoot d)/(Real.exp (2*m*(t-s))-1)) := by
  have hv := (solution_iff hd).mp h
  have hi : (∫ v, f 0 v) = m := (integral_congr_ae h.initial).trans hmass
  have hmass₀ : 0 < ∫ v, f 0 v := hi.symm ▸ hm
  have ht₀ : 0 < t := lt_of_le_of_lt hs hst
  have hbase := hv.asDensity hmass₀
  obtain ⟨P,hP,hPstd⟩ := hbase.normalize
  let g := P.densityFlow m⁻¹ (JQHL.positivePart f)
  have hmass' : initialMass (JQHL.positivePart f) = m := by
    rw [initialMass]
    change mass (densityMeasure (JQHL.rep (f 0))) = m
    rw [densityMeasure_congr (hv.slices 0 le_rfl).ae]
    exact hv.initial_mass.trans hmass
  rw [hmass'] at hP hPstd
  have htime : 0 < m*t := mul_pos hm ht₀
  have hoff := offset_weak hP.weakEq hPstd.normalized htime
  have hAt := hbase.at_scaled_time P ht₀.le
  rw [hmass'] at hAt
  have hrep : closedD (JQHL.positivePart f t) = closedD (f t) :=
    closedD_congr (hv.slices t ht₀.le).ae
  have hnorm : closedD (g (m*t)) = (ENNReal.ofReal m⁻¹)^2 * closedD (f t) := by
    simpa only [g, Similarity.densityFlow, inv_mul_cancel_left₀ hm.ne', hrep] using hAt
  have hDf_ne : production (f t) ≠ ⊤ := positive_time hd h hm hmass ht₀
  have hDf : closedD (f t) ≠ ⊤ := by
    rw [← production_eq (h.slices t ht₀.le)]
    exact hDf_ne
  have hDnorm_ne : closedD (g (m*t)) ≠ ⊤ := by
    rw [hnorm]
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) hDf
  have hscaled : scaled m (f t) = closedD (g (m*t)) := by
    rw [scaled, production_eq (h.slices t ht₀.le), hnorm,
      ENNReal.div_eq_inv_mul, ENNReal.inv_pow, ENNReal.ofReal_inv_of_pos hm]
  have hfactor : 0 < Real.exp (2*m*(t-s))-1 := by
    apply sub_pos.mpr
    apply Real.one_lt_exp_iff.mpr
    nlinarith
  have hfactor' : 0 < Real.exp (2*(m*t))-1 := by
    apply sub_pos.mpr
    apply Real.one_lt_exp_iff.mpr
    nlinarith
  have hcanon : canonicalDensity (densityPath g (m*t)) =ᵐ[volume] g (m*t) :=
    (hP.slices (m*t) htime.le).canonical_ae rfl
  have hdc : closedD (canonicalDensity (densityPath g (m*t))) = closedD (g (m*t)) :=
    closedD_congr hcanon
  have hoff' : (Real.exp (2*(m*t))-1) * (closedD (g (m*t))).toReal ≤
      (d:ℝ)+offsetRoot d := by
    rw [ScaledD, dissipationAt, hdc] at hoff
    exact hoff
  have htoReal : (closedD (g (m*t))).toReal ≤
      ((d:ℝ)+offsetRoot d)/(Real.exp (2*(m*t))-1) :=
    (le_div_iff₀ hfactor').2 (by nlinarith [hoff'])
  have hENN : closedD (g (m*t)) ≤ ENNReal.ofReal
      (((d:ℝ)+offsetRoot d)/(Real.exp (2*(m*t))-1)) := by
    rw [← ENNReal.ofReal_toReal hDnorm_ne]
    exact ENNReal.ofReal_le_ofReal htoReal
  have hden_le : Real.exp (2*m*(t-s))-1 ≤ Real.exp (2*(m*t))-1 := by
    apply sub_le_sub_right
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg hm.le hs]
  have hnum : 0 ≤ (d:ℝ)+offsetRoot d :=
    add_nonneg (Nat.cast_nonneg d) (offsetRoot_pos hd).le
  have hratio : ((d:ℝ)+offsetRoot d)/(Real.exp (2*(m*t))-1) ≤
      ((d:ℝ)+offsetRoot d)/(Real.exp (2*m*(t-s))-1) :=
    div_le_div_of_nonneg_left hnum hfactor hden_le
  rw [hscaled]
  exact hENN.trans (ENNReal.ofReal_le_ofReal hratio)

end
end Landau.Paper
