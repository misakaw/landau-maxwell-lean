module
public import Sharp.Optimal30Class
public import Sharp.OffsetPhysical
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Optimal
variable {d : ℕ}

open Landau.Velocity.Walk Landau.Dynamics Landau.Paper Landau.Paper.TwoBeamAudit
variable {ν : Curve d} {t C : ℝ} {f : ℝ → V d → ℝ}
variable {f₀ : V d → ℝ} {m s : ℝ}

/-- The normalized bound transfers to arbitrary physical mass and any
later observation interval, without a bound on the initial dissipation. -/
theorem physical_of_weak (hd : 2 ≤ d)
    (hb : ∀ μ : Curve d, Weak μ → Normalized (μ 0) → ∀ r, 0 < r → ScaledD μ r ≤ C)
    (hC : 0 ≤ C) (h : Solution f f₀) (hm : 0 < m)
    (hmass : (∫ v, f₀ v) = m) (hs : 0 ≤ s) (hst : s < t) :
    scaled m (f t) ≤ ENNReal.ofReal
      (C/(Real.exp (2*m*(t-s))-1)) := by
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
  have hweak := hb _ hP.weakEq hPstd.normalized _ htime
  have hAt := hbase.at_scaled_time P ht₀.le
  rw [hmass'] at hAt
  have hrep : closedD (JQHL.positivePart f t) = closedD (f t) :=
    closedD_congr (hv.slices t ht₀.le).ae
  have hnorm : closedD (g (m*t)) = (ENNReal.ofReal m⁻¹)^2 * closedD (f t) := by
    simpa only [g, Similarity.densityFlow, inv_mul_cancel_left₀ hm.ne', hrep] using hAt
  have hDf_ne : Paper.production (f t) ≠ ⊤ := Paper.positive_time hd h hm hmass ht₀
  have hDf : closedD (f t) ≠ ⊤ := by
    rw [← Paper.production_eq (h.slices t ht₀.le)]
    exact hDf_ne
  have hDnorm_ne : closedD (g (m*t)) ≠ ⊤ := by
    rw [hnorm]
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) hDf
  have hscaled : scaled m (f t) = closedD (g (m*t)) := by
    rw [scaled, Paper.production_eq (h.slices t ht₀.le), hnorm,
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
  have hweak' : (Real.exp (2*(m*t))-1) * (closedD (g (m*t))).toReal ≤
      C := by
    rw [ScaledD, dissipationAt, hdc] at hweak
    exact hweak
  have htoReal : (closedD (g (m*t))).toReal ≤
      C/(Real.exp (2*(m*t))-1) :=
    (le_div_iff₀ hfactor').2 (by nlinarith [hweak'])
  have hENN : closedD (g (m*t)) ≤ ENNReal.ofReal
      (C/(Real.exp (2*(m*t))-1)) := by
    rw [← ENNReal.ofReal_toReal hDnorm_ne]
    exact ENNReal.ofReal_le_ofReal htoReal
  have hden_le : Real.exp (2*m*(t-s))-1 ≤ Real.exp (2*(m*t))-1 := by
    apply sub_le_sub_right
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg hm.le hs]
  have hratio : C/(Real.exp (2*(m*t))-1) ≤
      C/(Real.exp (2*m*(t-s))-1) :=
    div_le_div_of_nonneg_left hC hfactor hden_le
  rw [hscaled]
  exact hENN.trans (ENNReal.ofReal_le_ofReal hratio)

/-- Arbitrary positive mass, arbitrary initial mean and energy, and no
finite initial production assumption. -/
def physicalConstants (d : ℕ) : Set ℝ := {K |
  ∀ (g : ℝ → V d → ℝ) (g₀ : V d → ℝ) (a r u : ℝ),
    Paper.Solution g g₀ → 0 < a → (∫ v, g₀ v) = a → 0 ≤ r → r < u →
    Paper.scaled a (g u) ≤ ENNReal.ofReal (K/(Real.exp (2*a*(u-r))-1))}

theorem physical_lower (hd : 2 ≤ d) (h : C ∈ physicalConstants d) :
    (d:ℝ)+1 ≤ C := by
  have hbound : (d:ℝ)+1 ≤ max C 0 := by
    apply Twin.necessary_cap hd (le_max_right _ _)
    intro g hg t ht
    have hs := (Paper.solution_iff hd).mpr hg.toInitialValue
    have hu := h g (g 0) 1 0 t hs zero_lt_one hg.unit le_rfl ht
    simp only [Paper.scaled,Paper.production_eq (hs.slices _ ht.le),
      ENNReal.ofReal_one,one_pow,div_one,mul_one,sub_zero] at hu
    have hp : 0 < Real.exp (2*t)-1 :=
      sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
    exact hu.trans (ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_right (le_max_left _ _) hp.le))
  exact (le_max_iff.mp hbound).resolve_right (not_le.mpr (by positivity))

#print axioms physical_of_weak
#print axioms physical_lower

end Optimal
end
end Landau.Sharp
