module
public import Sharp.TimeQuadrature
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000


private theorem max_deriv_nonneg {f : ℝ → ℝ} {t T : ℝ}
    (ht : 0 < t) (hT : t ≤ T) (hm : IsMaxOn f (Icc 0 T) t)
    (hd : DifferentiableAt ℝ f t) : 0 ≤ deriv f t := by
  have hlim := hd.hasDerivAt.tendsto_slope_zero_left
  apply ge_of_tendsto hlim
  have hh : ∀ᶠ a in 𝓝[<] (0:ℝ), a ∈ Ioi (-t) :=
    nhdsWithin_le_nhds (Ioi_mem_nhds (show -t < 0 by linarith))
  filter_upwards [eventually_mem_nhdsWithin, hh] with a ha hb
  change a < 0 at ha
  change -t < a at hb
  have he : f (t+a) ≤ f t := hm (show t+a ∈ Icc 0 T by constructor <;> linarith)
  exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr ha.le) (sub_nonpos.mpr he)

theorem cooperative_comparison {T q n : ℝ} (hT : 0 < T) (hq : 1 ≤ q) (hn : 1 ≤ n)
    {P Q PB QB F G : ℝ → ℝ}
    (hPcont : ContinuousOn P (Icc 0 T))
    (hQcont : ContinuousOn Q (Icc 0 T))
    (hPBcont : ContinuousOn PB (Icc 0 T))
    (hQBcont : ContinuousOn QB (Icc 0 T))
    (hPdiff : ∀ t ∈ Ioc 0 T, DifferentiableAt ℝ P t)
    (hQdiff : ∀ t ∈ Ioc 0 T, DifferentiableAt ℝ Q t)
    (hPBdiff : ∀ t ∈ Ioc 0 T, DifferentiableAt ℝ PB t)
    (hQBdiff : ∀ t ∈ Ioc 0 T, DifferentiableAt ℝ QB t)
    (hP : ∀ t ∈ Ioc 0 T, deriv P t ≤ -4*P t + 2*Q t + F t)
    (hQ : ∀ t ∈ Ioc 0 T, deriv Q t ≤ -2*n*Q t + 2*P t/q + G t)
    (hPB : ∀ t ∈ Ioc 0 T, -4*PB t + 2*QB t + F t < deriv PB t)
    (hQB : ∀ t ∈ Ioc 0 T, -2*n*QB t + 2*PB t/q + G t < deriv QB t)
    (hP0 : P 0 ≤ PB 0) (hQ0 : Q 0 ≤ QB 0) :
    (∀ t ∈ Icc 0 T, P t ≤ PB t) ∧ (∀ t ∈ Icc 0 T, Q t ≤ QB t) := by
  let m := fun t => max (P t-PB t) (Q t-QB t)
  have hc : ContinuousOn m (Icc 0 T) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuousOn_iff_continuous_domRestrict.mp (hPcont.sub hPBcont)).max
      (continuousOn_iff_continuous_domRestrict.mp (hQcont.sub hQBcont))
  obtain ⟨t, ht, hm⟩ := isCompact_Icc.exists_isMaxOn ⟨0,le_rfl,hT.le⟩ hc
  have hne : m t ≤ 0 := by
    by_contra! h
    have ht' : t ∈ Ioc 0 T := by
      refine ⟨lt_of_le_of_ne ht.1 ?_,ht.2⟩
      rintro rfl
      exact h.not_ge (max_le (sub_nonpos.mpr hP0) (sub_nonpos.mpr hQ0))
    rcases le_total (Q t-QB t) (P t-PB t) with hcase|hcase
    · have he : m t = P t-PB t := max_eq_left hcase
      have hmax : IsMaxOn (P-PB) (Icc 0 T) t := by
        intro a ha
        exact (le_max_left _ _).trans ((hm ha).trans_eq he)
      have hd := max_deriv_nonneg ht'.1 ht'.2 hmax ((hPdiff t ht').sub (hPBdiff t ht'))
      rw [deriv_sub (hPdiff t ht') (hPBdiff t ht')] at hd
      linarith only [hd,hP t ht',hPB t ht',h,he,hcase]
    · have he : m t = Q t-QB t := max_eq_right hcase
      have hmax : IsMaxOn (Q-QB) (Icc 0 T) t := by
        intro a ha
        exact (le_max_right _ _).trans ((hm ha).trans_eq he)
      have hd := max_deriv_nonneg ht'.1 ht'.2 hmax ((hQdiff t ht').sub (hQBdiff t ht'))
      rw [deriv_sub (hQdiff t ht') (hQBdiff t ht')] at hd
      have hq' : 0 < q := by linarith
      have hc' : 2/q ≤ 2*n := by rw [div_le_iff₀ hq']; nlinarith
      have h₁ := mul_le_mul_of_nonneg_left hcase (show 0 ≤ 2/q by positivity)
      have h₂ := mul_le_mul_of_nonneg_right hc' (show 0 ≤ Q t-QB t by linarith)
      have hh := h₁.trans h₂
      rw [show 2/q*(P t-PB t) = 2*P t/q-2*PB t/q by ring] at hh
      linarith only [hd,hQ t ht',hQB t ht',hh]
  exact ⟨fun _ ha => sub_nonpos.mp (le_of_max_le_left ((hm ha).trans hne)),
    fun _ ha => sub_nonpos.mp (le_of_max_le_right ((hm ha).trans hne))⟩

end
end Landau.Sharp
