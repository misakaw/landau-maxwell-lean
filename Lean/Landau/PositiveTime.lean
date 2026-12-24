module

public import Landau.PowerControl

@[expose] public section

/-! Positive-time ellipticity and uniform bounds for the regularized densities. -/

namespace Landau.Velocity
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal NNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

variable {d : ℕ} {f : Space d → ℝ} {C L p B : ℝ}

open Dynamics
variable {μ : Measure (Space d)} {ν : Curve d} {t r s κ : ℝ}

theorem MomentFlow.positive_diffusivity (h : MomentFlow ν) (ht : 0 < t) (i : Fin d) :
    0 < diffusivity (ν t) i := by
  have hd := h.dim
  refine ((h.normal t ht.le).diffusivity_nonneg hd i).lt_of_ne ?_
  intro he
  have hm : IsLocalMin (fun u => diffusivity (ν u) i) t := by
    filter_upwards [Ioi_mem_nhds ht] with u hu
    exact he.symm.le.trans ((h.normal u (le_of_lt hu)).diffusivity_nonneg hd i)
  have hz := hm.hasDerivAt_eq_zero (h.coefficient_diff i t ht)
  rw [driftRate,← he,sub_zero,mul_one] at hz
  have hp := order_pos hd
  have hd' : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  exact (by positivity : 0 < 4*(d:ℝ)/order d).ne' hz

theorem MomentFlow.elliptic (h : MomentFlow ν) (ht : 0 < t) :
    ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 ∧ ∀ i, κ ≤ diffusivity (ν t) i := by
  have hm : ∀ᶠ x in 𝓝[>] (0:ℝ), ∀ i, x < diffusivity (ν t) i :=
    eventually_all.mpr fun i => (eventually_lt_nhds
      (h.positive_diffusivity ht i)).filter_mono nhdsWithin_le_nhds
  obtain ⟨κ,hk,hm'⟩ := ((show ∀ᶠ x in 𝓝[>] (0:ℝ), x ∈ Ioo 0 1 from
    Ioo_mem_nhdsGT zero_lt_one).and hm).exists
  exact ⟨κ,hk.1,hk.2.le,fun i => (hm' i).le⟩

theorem smooth_lower (hrs : Rescaling r s) (hk : κ ≤ 1)
    (hm : ∀ i, κ ≤ diffusivity μ i) (i : Fin d) :
    κ ≤ smoothedCoeff (diffusivity μ) r s i := by
  have hu := mul_le_mul_of_nonneg_left (hm i) (sq_nonneg r)
  have hv := mul_le_mul_of_nonneg_left hk hrs.2.1.le
  rw [smoothedCoeff]
  nlinarith only [hu,hv,congrArg (fun y => y*κ) hrs.2.2]

theorem info_le_of_production {u : Space d → ℝ} {M : Fin d → ℝ} (hd : 2 ≤ d)
    (hk : 0 < κ) (hm : ∀ i, κ ≤ M i) (hb : production u M (order d) ≤ B) (i : Fin d) :
    info u i ≤ (B+d)/κ := by
  have hi (j : Fin d) : 0 ≤ info u j := energy_nonneg _ _
  have hs := Finset.single_le_sum (f := fun j => M j * info u j)
    (fun j _ => mul_nonneg (hk.le.trans (hm j)) (hi j)) (Finset.mem_univ i)
  have hr := div_nonneg (rotation_nonneg (u := u)) (order_pos hd).le
  rw [le_div_iff₀ hk,mul_comm]
  refine (mul_le_mul_of_nonneg_right (hm i) (hi i)).trans (hs.trans ?_)
  unfold production fisher at hb
  linarith

theorem Standard.bv_mix (h : Standard μ) (r : ℝ) (hs : 0 < s)
    (hb : ∀ i, info (logMix μ r s) i ≤ B) : BVBound (mix μ r s) (1+B) := by
  let _ := h.prob
  let _ := prob_logMix μ r hs
  let u := logMix μ r s
  have hu := h.prepared_mix r hs
  have hi (i : Fin d) : Integrable (D i (mix μ r s)) ∧ (∫ x, |D i (mix μ r s) x|) ≤ 1+B := by
    have he : D i (mix μ r s) = fun x => Real.exp (u x) * D i u x := by
      rw [← densityOf_logMix (μ := μ) r hs]
      exact funext fun x => D_exp i x hu.smooth
    rw [he]
    have hw := ((Mean.const (μ := law u) 1).add
      (mean_pair (hu.score i) (hu.score i))).to_volume hu.smooth.continuous
    have hx (x : Space d) : |Real.exp (u x) * D i u x| ≤
        Real.exp (u x) * (1 + D i u x * D i u x) := by
      rw [abs_mul,abs_of_pos (Real.exp_pos _)]
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      exact abs_le.mpr ⟨by nlinarith [sq_nonneg (D i u x+1)],
        by nlinarith [sq_nonneg (D i u x-1)]⟩
    have hf := hw.integrable.mono'
      (hu.smooth.continuous.rexp.mul (smooth_D i hu.smooth).continuous).aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hx x)
    refine ⟨hf,(integral_mono hf.abs hw.integrable hx).trans ?_⟩
    rw [hw.value]
    exact add_le_add le_rfl (hb i)
  exact ⟨density_mix r hs,smooth_mix _ _ hs,(mean_mix μ r hs).value.le,
    fun i => (hi i).1,fun i => (hi i).2⟩

theorem MomentFlow.smoothed_cap (h : MomentFlow ν) (hS : StaticEstimate d)
    (hrs : Rescaling r s) (ht : 0 < t) :
    smoothedProduction (ν t) r s ≤ decayCap (128*d) t := by
  have hd := h.dim
  have hd' : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hh := h.smoothed_decay hrs hS le_rfl ht.le
  rw [sub_zero] at hh
  exact hh.trans (decayProfile_le_cap (by positivity) ht (h.smoothed_nonneg hrs le_rfl))

theorem MomentFlow.uniform_bv (h : MomentFlow ν) (hS : StaticEstimate d) (ht : 0 < t) :
    ∃ C : ℝ, ∀ r s, Rescaling r s → BVBound (mix (ν t) r s) C := by
  obtain ⟨k,hk,hk',hm⟩ := h.elliptic ht
  refine ⟨1+(decayCap (128*d) t+d)/k,fun r s hrs =>
    (h.normal t ht.le).bv_mix r hrs.2.1 ?_⟩
  exact info_le_of_production h.dim hk (smooth_lower hrs hk' hm) (h.smoothed_cap hS hrs ht)

theorem MomentFlow.uniform_power (h : MomentFlow ν) (hS : StaticEstimate d) (ht : 0 < t) :
    ∃ p L : ℝ, Real.HolderConjugate d p ∧ 0 ≤ L ∧
      ∀ r s, Rescaling r s → PowerControl (mix (ν t) r s) p L := by
  obtain ⟨C,hc⟩ := h.uniform_bv hS ht
  obtain ⟨p,L,hp,hl,hu⟩ := BVBound.uniform_power h.dim C
  exact ⟨p,L,hp,hl,fun r s hrs => hu _ (hc r s hrs)⟩

theorem MomentFlow.endpoint_power (h : MomentFlow ν) (hS : StaticEstimate d) (ht : 0 < t)
    (hf : Density f) (he : ν t = densityMeasure f) :
    ∃ p L : ℝ, 1 < p ∧ 0 ≤ L ∧ PowerControl f p L ∧
      ∀ n, PowerControl (regDensity f n) p L := by
  obtain ⟨p,L,hp,hl,hu⟩ := h.uniform_power hS ht
  rw [he] at hu
  have hn : Standard (densityMeasure f) := he ▸ h.normal t ht.le
  have hb (n : ℕ) : PowerControl (regDensity f n) p L := hu _ _ (rescaling_reg n)
  have hi := hf.gaussian_L1 (fun n => (rescaling_reg n).1)
    (fun n => (rescaling_reg n).2.1) tendsto_regR tendsto_regS
  exact ⟨p,L,hp.symm.lt,hl,PowerControl.of_L1 hf hp.symm.nonneg hl hn.reg_density hb hi,hb⟩

end
end Landau.Velocity
