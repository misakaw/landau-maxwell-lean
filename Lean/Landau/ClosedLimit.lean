module

public import Landau.PreparedClosed

@[expose] public section

/-! Joint lower semicontinuity of the closed energy in roots and coefficients. -/

namespace Landau.Velocity
open MeasureTheory Set Filter Topology Dynamics
open scoped ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000

variable {d : ℕ} {ρ : Space d → ℝ} {σ : ℕ → Space d → ℝ}

theorem closedF_lsc (hd : 2 ≤ d) (h : Density ρ) (hs : Standard (densityMeasure ρ))
    (hi : ∀ n, Density (σ n)) (hn : ∀ n, Standard (densityMeasure (σ n)))
    (hr : Tendsto (fun n => densityRootL2 (σ n) (hi n).integrable (hi n).nonneg) atTop
      (𝓝 (densityRootL2 ρ h.integrable h.nonneg)))
    (hm : ∀ i, Tendsto (fun n => diffusivity (densityMeasure (σ n)) i) atTop
      (𝓝 (diffusivity (densityMeasure ρ) i))) :
    closedF ρ ≤ liminf (fun n => closedF (σ n)) atTop := by
  let w n := graphWeights (diffusivity (densityMeasure (σ n))) (order d)
  let w₀ := graphWeights (diffusivity (densityMeasure ρ)) (order d)
  have hc (c : GraphChannel d) : Tendsto (fun n => w n c) atTop (𝓝 (w₀ c)) := by
    rcases c with i|⟨i,j⟩
    · exact hm i
    · exact tendsto_const_nhds
  have hg := graphEnergy_lsc hr hc
  have mp : Monotone (fun x : ℝ≥0∞ => 4*x) :=
    fun _ _ hle => mul_le_mul_right hle _
  have hm4 := mp hg
  dsimp only at hm4
  rw [mp.map_liminf_of_continuousAt _ (ENNReal.continuous_const_mul
    (by norm_num : (4:ℝ≥0∞) ≠ ⊤)).continuousAt] at hm4
  rw [h.closedF_eq_graph hd hs]
  simp_rw [fun n => (hi n).closedF_eq_graph hd (hn n)]
  exact hm4

theorem closedD_of_standard (h : Standard (densityMeasure ρ)) :
    closedD ρ = closedF ρ - ENNReal.ofReal d := by
  rw [closedD,h.mass_one,one_pow,mul_one]

theorem closedD_lsc_of_F (hs : Standard (densityMeasure ρ))
    (hn : ∀ n, Standard (densityMeasure (σ n)))
    (hf : closedF ρ ≤ liminf (fun n => closedF (σ n)) atTop) :
    closedD ρ ≤ liminf (fun n => closedD (σ n)) atTop := by
  have mp : Monotone (fun x : ℝ≥0∞ => x - ENNReal.ofReal d) :=
    fun _ _ hle => tsub_le_tsub_right hle _
  have hm := mp hf
  have hc (z : ℝ≥0∞) : ContinuousAt (fun x => x - ENNReal.ofReal d) z :=
    (ENNReal.tendsto_sub (.inr ENNReal.ofReal_ne_top)).comp
      (tendsto_id.prodMk_nhds tendsto_const_nhds)
  dsimp only at hm
  rw [mp.map_liminf_of_continuousAt _ (hc _)] at hm
  rw [closedD_of_standard hs]
  simp_rw [fun n => closedD_of_standard (hn n)]
  exact hm

/-- Explicit positive approximating scales at every natural index, including zero. -/
def regS (n : ℕ) : ℝ := 1 / ((n:ℝ)+2)
def regR (n : ℕ) : ℝ := Real.sqrt (1 - regS n)

theorem rescaling_reg (n : ℕ) : Rescaling (regR n) (regS n) := by
  have h0 : 0 < regS n := by unfold regS; positivity
  have h1 : regS n < 1 := by
    unfold regS
    rw [div_lt_iff₀ (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  refine ⟨Real.sqrt_pos.2 (sub_pos.mpr h1),h0,?_⟩
  rw [regR,Real.sq_sqrt (sub_nonneg.mpr h1.le),sub_add_cancel]

theorem tendsto_regS : Tendsto regS atTop (𝓝 0) := by
  have ht := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
  refine ht.congr (fun n => ?_)
  simp only [regS,Function.comp_apply,Nat.cast_add,Nat.cast_one]
  ring

theorem tendsto_regR : Tendsto regR atTop (𝓝 1) := by
  have ht := (Real.continuous_sqrt.tendsto (1 - 0)).comp
    ((tendsto_const_nhds (x := (1:ℝ))).sub tendsto_regS)
  simp only [sub_zero,Real.sqrt_one,Function.comp_def] at ht
  exact ht

def regDensity (ρ : Space d → ℝ) (n : ℕ) := mix (densityMeasure ρ) (regR n) (regS n)
def regProd (ρ : Space d → ℝ) (n : ℕ) :=
  smoothedProduction (densityMeasure ρ) (regR n) (regS n)

theorem Standard.reg_density (hs : Standard (densityMeasure ρ)) (n : ℕ) :
    Density (regDensity ρ n) := by
  let _ := hs.prob
  exact density_mix (regR n) (rescaling_reg n).2.1

theorem Standard.reg_standard (hs : Standard (densityMeasure ρ)) (n : ℕ) :
    Standard (densityMeasure (regDensity ρ n)) := by
  unfold regDensity
  rw [hs.measure_mix (regR n) (rescaling_reg n).2.1]
  exact hs.mixed_standard (regR n) (rescaling_reg n)

theorem Standard.reg_diffusivity (hs : Standard (densityMeasure ρ)) (hd : 2 ≤ d) (i : Fin d) :
    Tendsto (fun n => diffusivity (densityMeasure (regDensity ρ n)) i) atTop
      (𝓝 (diffusivity (densityMeasure ρ) i)) := by
  unfold regDensity
  simp_rw [fun n => hs.coeff_mix hd (rescaling_reg n)]
  simpa only [one_pow,one_mul,add_zero,smoothedCoeff] using
    ((tendsto_regR.pow 2).mul_const (diffusivity (densityMeasure ρ) i)).add tendsto_regS

def RootLimit (h : Density ρ) (hs : Standard (densityMeasure ρ)) : Prop :=
  Tendsto (fun n => densityRootL2 (regDensity ρ n) (hs.reg_density n).integrable
    (hs.reg_density n).nonneg) atTop (𝓝 (densityRootL2 ρ h.integrable h.nonneg))

theorem reg_lsc (hd : 2 ≤ d) (h : Density ρ) (hs : Standard (densityMeasure ρ))
    (hr : RootLimit h hs) : closedF ρ ≤ liminf (fun n => closedF (regDensity ρ n)) atTop :=
  closedF_lsc hd h hs hs.reg_density hs.reg_standard hr (hs.reg_diffusivity hd)

end
end Landau.Velocity
