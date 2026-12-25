module
public import Sharp.MatrixRate
public import Sharp.Localization
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal
open Landau.Dynamics
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {d : ℕ} {ν : Curve d} {a t : ℝ}

/-- Remove the regularization at a fixed positive time. This does not
use absolute continuity or a finite entropy bound at the initial time. -/
theorem cap_of_smoothed (hv : MomentFlow ν) (ht : 0 < t) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ n, smoothedProduction (ν t) (regR n) (regS n) ≤ decayCap C t) :
    ScaledD ν t ≤ C := by
  have hp : 0 < Real.exp (2*t)-1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by linarith))
  obtain ⟨hf,he⟩ := hv.canonical (static_estimate hv.dim) ht
  have hs : Standard (densityMeasure (canonicalDensity (ν t))) := he ▸ hv.normal t ht.le
  have hl := regProd_lsc hf hv.dim hs (hf.root_limit hs)
    (fun n => hs.prepared_mix _ (rescaling_reg n).2.1)
  have ha : closedD (canonicalDensity (ν t)) ≤ ENNReal.ofReal (decayCap C t) := by
    apply hl.trans
    refine liminf_le_of_frequently_le (Eventually.frequently (Eventually.of_forall fun n => ?_))
    change ENNReal.ofReal (regProd _ n) ≤ _
    rw [regProd,← he]
    exact ENNReal.ofReal_le_ofReal (h n)
  rw [ScaledD,mul_comm,← le_div_iff₀ hp,dissipationAt]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top ha).trans_eq
    (ENNReal.toReal_ofReal (div_nonneg hC hp.le))

/-- Isotropic covariance suffices. The law itself can have any angular
dependence, and the dimension may be two. -/
theorem isotropic_along (hv : MomentFlow ν) (hi : Isotropic (ν 0)) (ha : 0 ≤ a) :
    Improved.Along (d:ℝ) ν a t := by
  intro n s hs v hprob hr _
  let _ := hprob
  apply isotropic_rate hv.dim hr
  have h₀ := ha.trans hs.1
  have hn := hv.normal s h₀
  let _ := hn.prob
  intro i
  unfold v
  rw [hn.mixed_diffusion _ hv.dim (rescaling_reg n),hv.prescribed_eq h₀,
    smoothedCoeff,prescribed,hi.coeff hv.dim]
  simpa using (rescaling_reg n).2.2

/-- The comparison also holds for an infinite initial value. -/
theorem isotropic_comparison (hv : MomentFlow ν) (hi : Isotropic (ν 0))
    (ha : 0 ≤ a) (hat : a < t) {ρ σ : Space d → ℝ} (hf : Density ρ) (hg : Density σ)
    (hρ : ν a = densityMeasure ρ) (hσ : ν t = densityMeasure σ) :
    closedD σ ≤ extendedDecayProfile d (t-a) (closedD ρ) := by
  have hd := hv.dim
  have hd' : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  exact Improved.endpoints hv hd' ha hat (isotropic_along hv hi ha) hf hg hρ hσ

theorem isotropic_cap (hw : Weak ν) (hi : Isotropic (ν 0)) (ht : 0 < t) :
    ScaledD ν t ≤ (d:ℝ) := by
  have hv := hw.momentFlow hi.toStandard
  have hd := hw.dim
  have hd' : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  refine cap_of_smoothed hv ht hd'.le fun n => ?_
  have hs := Improved.on_interval hv hd' le_rfl ht.le (isotropic_along hv hi le_rfl) n
  rw [sub_zero] at hs
  exact hs.trans (decayProfile_le_cap hd' ht (hv.smoothed_nonneg (rescaling_reg n) le_rfl))

#print axioms cap_of_smoothed
#print axioms isotropic_along
#print axioms isotropic_comparison
#print axioms isotropic_cap
end
end Landau.Sharp
