module
public import Sharp.Contraction
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {d : ℕ} {μ : Measure (Space d)} {ν ξ : Curve d} {t : ℝ}

/-- Positive-time lower semicontinuity under moment-preserving bounded
reweighting of the initial datum. No Gaussian description of the kernel
or fourth moment of the original law is needed. -/
theorem bounded_lsc (hd : 2 ≤ d) (hv : MomentFlow ν) (ht : 0 < t)
    {w : ℕ → Space d → ℝ} {X : ℕ → Curve d}
    (hx : ∀ n, MomentFlow (X n))
    (hw : ∀ n, Measurable (w n)) (hb : ∀ n x, w n x ∈ Icc (0:ℝ) 2)
    (hl : ∀ x, Tendsto (fun n => w n x) atTop (𝓝 1))
    (he : ∀ n, X n 0 = (ν 0).withDensity (fun x => ENNReal.ofReal (w n x)))
    (hm : ∀ n, diffusivity (X n 0) = diffusivity (ν 0)) :
    closedD (canonicalDensity (ν t)) ≤
      liminf (fun n => closedD (canonicalDensity (X n t))) atTop := by
  have := (hv.normal 0 le_rfl).prob
  have hz : Tendsto (fun n => ∫ x, |w n x-1| ∂ν 0) atTop (𝓝 0) := by
    have h : Tendsto (fun n => ∫ x, |w n x-1| ∂ν 0) atTop
        (𝓝 (∫ _x, (0:ℝ) ∂ν 0)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ)) ?_ (integrable_const _) ?_ ?_
      · intro n
        exact (continuous_abs.measurable.comp
          ((hw n).sub (measurable_const (a := (1:ℝ))))).aestronglyMeasurable
      · intro n
        refine ae_of_all _ fun x => ?_
        rw [Real.norm_eq_abs,abs_abs,abs_le]
        constructor <;> linarith [(hb n x).1,(hb n x).2]
      refine ae_of_all _ fun x => ?_
      simpa only [sub_self,abs_zero] using ((hl x).sub_const 1).abs
    simpa only [integral_zero] using h
  have hl1 : Tendsto (fun n => ∫ x, |canonicalDensity (X n t) x-canonicalDensity (ν t) x|)
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hz ?_ ?_
    · exact fun _ => integral_nonneg fun _ => abs_nonneg _
    exact fun n => density_contraction hd (hx n) hv (hw n) (hb n) (he n) (hm n) ht
  obtain ⟨hp,ep⟩ := hv.canonical (static_estimate hd) ht
  have hq n := ((hx n).canonical (static_estimate hd) ht).1
  have eq n := ((hx n).canonical (static_estimate hd) ht).2
  have hs : Standard (densityMeasure (canonicalDensity (ν t))) := ep ▸ hv.normal t ht.le
  have hs' n : Standard (densityMeasure (canonicalDensity (X n t))) :=
    (eq n) ▸ (hx n).normal t ht.le
  apply closedD_lsc_of_F hs hs'
  apply closedF_lsc hd hp hs hq hs'
  · exact Dynamics.densityRootL2_tendsto_of_L1 (fun n => (hq n).integrable) hp.integrable
      (fun n => (hq n).nonneg) hp.nonneg hl1
  intro i
  refine tendsto_const_nhds.congr fun n => ?_
  rw [← ep,← eq,hv.prescribed_eq ht.le,(hx n).prescribed_eq ht.le,
    prescribed,prescribed,hm]

theorem transfer_cap (hd : 2 ≤ d) (hv : MomentFlow ν) (ht : 0 < t)
    {w : ℕ → Space d → ℝ} {X : ℕ → Curve d}
    (hx : ∀ n, MomentFlow (X n))
    (hw : ∀ n, Measurable (w n)) (hb : ∀ n x, w n x ∈ Icc (0:ℝ) 2)
    (hl : ∀ x, Tendsto (fun n => w n x) atTop (𝓝 1))
    (he : ∀ n, X n 0 = (ν 0).withDensity (fun x => ENNReal.ofReal (w n x)))
    (hm : ∀ n, diffusivity (X n 0) = diffusivity (ν 0))
    {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ n, (Real.exp (2*t)-1) * dissipationAt (X n) t ≤ C) :
    (Real.exp (2*t)-1) * dissipationAt ν t ≤ C := by
  have hp : 0 < Real.exp (2*t)-1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr (by linarith))
  have hh : closedD (canonicalDensity (ν t)) ≤ ENNReal.ofReal (C/(Real.exp (2*t)-1)) := by
    apply (bounded_lsc hd hv ht hx hw hb hl he hm).trans
    refine liminf_le_of_frequently_le ?_
    apply Eventually.frequently
    refine Eventually.of_forall fun n => ?_
    obtain ⟨hf,ef⟩ := (hx n).canonical (static_estimate hd) ht
    have hn := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      ((hx n).positive_cap (static_estimate hd) ht hf ef)
    have hu := ENNReal.ofReal_le_ofReal ((le_div_iff₀ hp).mpr
      (by rw [mul_comm];exact h n : dissipationAt (X n) t * (Real.exp (2*t)-1) ≤ C))
    rwa [dissipationAt,ENNReal.ofReal_toReal hn] at hu
  rw [mul_comm,← le_div_iff₀ hp,dissipationAt]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hh).trans_eq
    (ENNReal.toReal_ofReal (div_nonneg hC hp.le))

#print axioms bounded_lsc
#print axioms transfer_cap
end
end Landau.Sharp
