module

public import Landau.StretchIntegral

@[expose] public section

/-! Deterministic rescaling of the local SDE, including the mean-square
convergence of its sums over arbitrary partitions. -/

namespace Landau.Velocity.Atom
open MeasureTheory Set Filter Topology Walk
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000

variable {d : ℕ} {μ : Measure (Space d)} {z : Space d} {h t : ℝ}


variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {X : ℝ → Ω → Space d} {B : Axis d → ℝ → Ω → ℝ} {s T r C : ℝ}

theorem shrink_partition (hh : 0 < h) {π : ℕ → ℝ} {N : ℕ}
    (hp : Partition π N T (h*r)) :
    Partition (fun i => h⁻¹ * π i) N (h⁻¹*T) r where
  start := by rw [hp.start,mul_zero]
  endpt := by rw [hp.endpt]
  mono := fun _ _ hi => mul_le_mul_of_nonneg_left (hp.mono hi) (by positivity)
  size i hi := by
    rw [← mul_sub]
    exact (mul_le_mul_of_nonneg_left (hp.size i hi) (inv_pos.mpr hh).le).trans_eq
      (inv_mul_cancel_left₀ hh.ne' _)

theorem unscaled_control (μ : Measure (Space d)) (z : Space d) (hh : 0 < h)
    (hm : ∀ t, Measurable (X t)) (hg : IncrementControl P X C (h⁻¹*T)) :
    IncrementControl P (unscaled μ z h X) (stretchCost μ h*C*h⁻¹) T := by
  have hu := stretchCost_pos μ h
  have hc := hg.nonneg
  refine ⟨by positivity,fun s t hs hst ht => ?_⟩
  have hi := hg.increments (h⁻¹*s) (h⁻¹*t) (by positivity)
    (mul_le_mul_of_nonneg_left hst (by positivity)) (mul_le_mul_of_nonneg_left ht (by positivity))
  have hb := stretch_bound μ h ((hm _).sub (hm _)) hi.1
  simp only [unscaled,fromAtom,add_sub_add_left_eq_sub,← stretch_sub]
  exact ⟨hb.1,hb.2.trans ((mul_le_mul_of_nonneg_left hi.2 hu.le).trans_eq (by ring))⟩

theorem Compatible.unscale_equation [NeZero d] (hz : Compatible μ z) (hh : 0 < h)
    (hs : IntegralEquation P (scaledDrift μ z h) (localK μ z h) B X (fun _ => 0))
    (hm : ∀ i t, Measurable (B i t)) :
    IntegralEquation P drag (physicalK μ) (accelerated B h⁻¹) (unscaled μ z h X)
      (fun _ => z) where
  initial := by
    filter_upwards [hs.initial] with w hw
    simp [unscaled,hw]
  measurable _ := (fromAtom_smooth _ _ _).continuous.measurable.comp (hs.measurable _)
  paths w := (fromAtom_smooth _ _ _).continuous.comp_continuousOn
    ((hs.paths w).comp (continuousOn_const.mul continuousOn_id)
      (fun _ ht => mul_nonneg (inv_pos.mpr hh).le ht))
  limit T ht ε he := by
    have hu := stretchCost_pos μ h
    obtain ⟨r,hr,hp⟩ := hs.limit (h⁻¹*T) (by positivity) (ε/stretchCost μ h) (by positivity)
    refine ⟨h*r,by positivity,fun π N hπ => ?_⟩
    let q := fun i => h⁻¹ * π i
    have hw := hp q N (shrink_partition hh hπ)
    have hi : Measurable (itoSum (scaledDrift μ z h) (localK μ z h) B X
        (fun _ => 0) q N) := by
      change Measurable (fun w => itoSum (scaledDrift μ z h) (localK μ z h) B X (fun _ => 0) q N w)
      simp only [sums_split,zero_add]
      exact (timeSums_meas (fun t => (localSystem μ z h).drift_smooth.continuous.measurable.comp
        (hs.measurable t)) q N).add (stochastic_meas (local_rep μ z h).cont hm hs.measurable q N)
    have hv := stretch_bound μ h ((hs.measurable _).sub hi) hw.1
    simp only [hz.residual_ito hh]
    exact ⟨hv.1,hv.2.trans_lt ((mul_lt_mul_of_pos_left hw.2 hu).trans_eq
      (mul_div_cancel₀ _ hu.ne'))⟩

variable [NeZero d] {E : Experiment d}

def Compatible.restored (hz : Compatible μ z) (hh : 0 < h) (hc : E.ContinuousPaths)
    (hb : StandardDrivers E.P E.information E.brown) : Motion E.P μ z where
  info := acceleratedInfo E.information (inv_pos.mpr hh)
  noise := accelerated E.brown h⁻¹
  path := unscaled μ z h (E.path (localModel μ z h))
  standard := hb.speed (inv_pos.mpr hh)
  adapted _ := (fromAtom_smooth _ _ _).continuous.measurable.comp (E.path_adapted _ _)
  eqn := hz.unscale_equation hh (local_sde hc _ _ _) E.brown_meas
  control T ht := by
    obtain ⟨C,hd⟩ := E.path_control (localModel μ z h) (h⁻¹*T) (by positivity)
    exact ⟨_,unscaled_control μ z hh (E.path_meas _) hd⟩


end
end Landau.Velocity.Atom
