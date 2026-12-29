module
public import Sharp.Early28Base
public import Mathlib.Analysis.Calculus.Deriv.Abs
@[expose] public section
namespace Landau.Sharp
open Set Filter Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000

theorem deficit29_max_deriv_nonneg {f : ℝ → ℝ} {t T : ℝ}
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

/-- Componentwise barrier for a finite regular-singular linear system after
dividing the error by its prescribed power of `r`. The matrix entries may
depend on `r`; only their absolute envelope is used. -/
theorem deficit29_componentwise_barrier
    {ι : Type*} [Fintype ι] [Nonempty ι]
    {T : ℝ} (_hT : 0 < T)
    (u : ι → ℝ → ℝ) (a : ℝ → ι → ι → ℝ) (q : ℝ → ι → ℝ)
    (d e R : ι → ℝ) (Abar : ι → ι → ℝ)
    (hcont : ∀ i, ContinuousOn (u i) (Icc 0 T))
    (hinit : ∀ i, |u i 0| ≤ e i)
    (he : ∀ i, 0 < e i)
    (hR : ∀ i, 0 ≤ R i)
    (hAbar : ∀ i j, 0 ≤ Abar i j)
    (hA : ∀ i j r, r ∈ Ioc 0 T → |a r i j| ≤ Abar i j)
    (hq : ∀ i r, r ∈ Ioc 0 T → |q r i| ≤ R i)
    (hbar : ∀ i, (d i)*e i > (∑ j, Abar i j * e j) + R i)
    (hode : ∀ i r, r ∈ Ioc 0 T →
      HasDerivAt (u i)
        ((∑ j, a r i j * u j r + q r i - d i * u i r) / r) r) :
    ∀ i r, r ∈ Icc 0 T → |u i r| ≤ e i := by
  classical
  intro i₀ t ht
  let m : ℝ → ℝ := fun r =>
    Finset.univ.sup' Finset.univ_nonempty (fun i => |u i r| / e i)
  have hmcont : ContinuousOn m (Icc 0 t) := by
    unfold m
    apply ContinuousOn.finset_sup'_apply Finset.univ_nonempty
    intro i hi
    rcases ht with ⟨ht0,htT⟩
    have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc le_rfl htT
    exact ((hcont i).mono hsub).abs.div_const (e i)
  have hm0 : m 0 ≤ 1 := by
    unfold m
    apply Finset.sup'_le
    intro i hi
    rw [div_le_one (he i)]
    exact hinit i
  by_contra hnot
  have hbad : m t > 1 := by
    have hratio : 1 < |u i₀ t| / e i₀ := (one_lt_div (he i₀)).2 (lt_of_not_ge hnot)
    have h := Finset.le_sup' (f := fun j => |u j t| / e j) (by simp : i₀ ∈ Finset.univ)
    exact lt_of_lt_of_le hratio h
  rcases ht with ⟨ht0,htT⟩
  obtain ⟨s, hs, hsmax⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc 0 t).Nonempty from ⟨0, by simp [ht0]⟩) hmcont
  have hspos : 0 < s := by
    by_contra hn
    have hs0 : s = 0 := le_antisymm (le_of_not_gt hn) hs.1
    have hle := hsmax (show t ∈ Icc 0 t by exact ⟨ht0, le_rfl⟩)
    rw [hs0] at hle
    exact (not_le_of_gt hbad) (hle.trans hm0)
  have hms : 1 < m s := lt_of_lt_of_le hbad (hsmax ⟨ht0, le_rfl⟩)
  obtain ⟨k, hk, hcontact⟩ :=
    Finset.exists_mem_eq_sup' (s := Finset.univ) (H := Finset.univ_nonempty)
      (f := fun j => |u j s| / e j)
  have hmaxk : IsMaxOn (fun r => |u k r| / e k) (Icc 0 t) s := by
    intro r hr
    have hle := Finset.le_sup' (f := fun j => |u j r| / e j) (by simp : k ∈ Finset.univ)
    calc
      |u k r| / e k ≤ m r := hle
      _ ≤ m s := hsmax hr
      _ = |u k s| / e k := by simpa [m] using hcontact
  have hUs : |u k s| / e k = m s := by simpa [m] using hcontact.symm
  have hUk : u k s ≠ 0 := by
    intro hz
    rw [hz, abs_zero, zero_div] at hUs
    linarith
  have hodek := hode k s ⟨hspos, le_trans hs.2 htT⟩
  let du := (∑ j, a s k j * u j s + q s k - d k * u k s) / s
  have hderivphi : DifferentiableAt ℝ (fun r => |u k r| / e k) s := by
    have habs := (hasDerivAt_abs hUk).comp s hodek
    exact habs.div_const (e k) |>.differentiableAt
  have hmaxderiv := deficit29_max_deriv_nonneg hspos hs.2 hmaxk hderivphi
  have hderiv_eq := hderivphi.hasDerivAt.deriv
  have hsum : (∑ j, a s k j * u j s) ≤ m s * ∑ j, Abar k j * e j := by
    calc
      (∑ j, a s k j * u j s) ≤ ∑ j, Abar k j * (e j * m s) := by
        apply Finset.sum_le_sum
        intro j hj
        have hratio : |u j s| / e j ≤ m s :=
          Finset.le_sup' (f := fun l => |u l s| / e l) (by simp : j ∈ Finset.univ)
        have hu : |u j s| ≤ e j * m s := by
          have hh := (div_le_iff₀ (he j)).mp hratio
          nlinarith
        have ha := hA k j s ⟨hspos, le_trans hs.2 htT⟩
        have hprod : a s k j * u j s ≤ |a s k j| * |u j s| := by
          calc
            a s k j * u j s ≤ |a s k j * u j s| := le_abs_self _
            _ = |a s k j| * |u j s| := abs_mul _ _
        have hupper : |a s k j| * |u j s| ≤ Abar k j * (e j * m s) :=
          mul_le_mul ha hu (abs_nonneg _) (hAbar k j)
        exact le_trans hprod hupper
      _ = m s * ∑ j, Abar k j * e j := by
        calc
          ∑ j, Abar k j * (e j * m s) = (∑ j, Abar k j * e j) * m s := by
            calc
              ∑ j, Abar k j * (e j * m s) = ∑ j, (Abar k j * e j) * m s := by
                apply Finset.sum_congr rfl
                intro j hj
                ring
              _ = (∑ j, Abar k j * e j) * m s := by rw [← Finset.sum_mul]
          _ = m s * ∑ j, Abar k j * e j := mul_comm _ _
  have hqle : q s k ≤ R k := le_trans (le_abs_self _) (hq k s ⟨hspos, le_trans hs.2 htT⟩)
  have hsumR : (∑ j, a s k j * u j s) + q s k ≤
      m s * (∑ j, Abar k j * e j) + R k := by linarith
  have hneg : (∑ j, a s k j * u j s) + q s k - d k * (e k * m s) < 0 := by
    have hstrict := hbar k
    have hM : 1 < m s := hms
    have hC : 0 ≤ ∑ j, Abar k j * e j := Finset.sum_nonneg fun j hj => mul_nonneg (hAbar k j) (he j).le
    have hRk := hR k
    have hmul : (∑ j, Abar k j * e j) * m s + R k < d k * e k * m s := by
      nlinarith [hstrict, hC, hRk, hM]
    nlinarith [hsumR, hmul]
  by_cases hu : 0 < u k s
  · have habs : HasDerivAt (fun r => |u k r|) du s := by
      have hh := (hasDerivAt_abs_pos hu).comp s hodek
      change HasDerivAt (fun r => |u k r|) (1 * du) s at hh
      simpa [du] using hh
    have hphi : HasDerivAt (fun r => |u k r| / e k) (du / e k) s :=
      habs.div_const (e k)
    have hval : u k s = e k * m s := by
      rw [abs_of_pos hu] at hUs
      have hUs' : u k s / e k = m s := by simpa [abs_of_pos hu] using hUs
      field_simp [ne_of_gt (he k)] at hUs'
      nlinarith [hUs']
    have hderivneg : deriv (fun r => |u k r| / e k) s < 0 := by
      rw [hphi.deriv]
      have hspos' : 0 < s := hspos
      have hepos : 0 < e k := he k
      have : (∑ j, a s k j * u j s) + q s k - d k * u k s < 0 := by
        rw [hval]
        exact hneg
      have hden : 0 < s * e k := mul_pos hspos' hepos
      have h' : ((∑ j, a s k j * u j s + q s k - d k * u k s) / s) / e k < 0 := by
        have hh : (∑ j, a s k j * u j s + q s k - d k * u k s) / (s*e k) < 0 :=
          div_neg_of_neg_of_pos this hden
        simpa only [div_div] using hh
      exact h'
    exact (not_lt_of_ge hmaxderiv hderivneg)
  · have huneg : u k s < 0 := lt_of_le_of_ne (le_of_not_gt hu) hUk
    have habs : HasDerivAt (fun r => |u k r|) (-du) s := by
      have hh := (hasDerivAt_abs_neg huneg).comp s hodek
      change HasDerivAt (fun r => |u k r|) (-1 * du) s at hh
      simpa [du] using hh
    have hphi : HasDerivAt (fun r => |u k r| / e k) (-du / e k) s :=
      habs.div_const (e k)
    have hval : -u k s = e k * m s := by
      rw [abs_of_neg huneg] at hUs
      have hUs' : -u k s / e k = m s := by simpa [abs_of_neg huneg] using hUs
      field_simp [ne_of_gt (he k)] at hUs'
      nlinarith [hUs']
    have hneg' : -(∑ j, a s k j * u j s) - q s k + d k * u k s < 0 := by
      have hAneg : -(∑ j, a s k j * u j s) ≤ m s * ∑ j, Abar k j * e j := by
        have hpoint : ∀ j, -(a s k j * u j s) ≤ m s * (Abar k j * e j) := by
          intro j
          have ha := hA k j s ⟨hspos, le_trans hs.2 htT⟩
          have hratio : |u j s| / e j ≤ m s :=
            Finset.le_sup' (f := fun l => |u l s| / e l) (by simp : j ∈ Finset.univ)
          have hu' : |u j s| ≤ e j * m s := by
            have hh := (div_le_iff₀ (he j)).mp hratio
            nlinarith
          have hp : -(a s k j * u j s) ≤ |a s k j| * |u j s| := by
            calc
              -(a s k j * u j s) ≤ |-(a s k j * u j s)| := le_abs_self _
              _ = |a s k j| * |u j s| := by rw [abs_neg, abs_mul]
          have hq' : |a s k j| * |u j s| ≤ Abar k j * (e j * m s) :=
            mul_le_mul ha hu' (abs_nonneg _) (hAbar k j)
          nlinarith [hp, hq']
        calc
          -(∑ j, a s k j * u j s) = ∑ j, -(a s k j * u j s) := by rw [Finset.sum_neg_distrib]
          _ ≤ ∑ j, m s * (Abar k j * e j) := Finset.sum_le_sum fun j hj => hpoint j
          _ = m s * ∑ j, Abar k j * e j := by rw [Finset.mul_sum]
      have hqneg : -q s k ≤ R k := le_trans (neg_le_abs _) (hq k s ⟨hspos, le_trans hs.2 htT⟩)
      have hstrict := hbar k
      have hC : 0 ≤ ∑ j, Abar k j * e j := Finset.sum_nonneg fun j hj => mul_nonneg (hAbar k j) (he j).le
      have hmul : (∑ j, Abar k j * e j) * m s + R k < d k * e k * m s := by
        nlinarith [hstrict,hC,hR k,hms]
      nlinarith [hval,hAneg,hqneg,hmul]
    have hderivneg : deriv (fun r => |u k r| / e k) s < 0 := by
      rw [hphi.deriv]
      have hden : 0 < s * e k := mul_pos hspos (he k)
      have hnum : -(∑ j, a s k j * u j s) - q s k + d k * u k s < 0 := hneg'
      have : -((∑ j, a s k j * u j s) + q s k - d k * u k s) < 0 := by
        nlinarith [hnum]
      have hcalc : -du / e k < 0 := by
        have h' : -((∑ j, a s k j * u j s + q s k - d k * u k s) / (s*e k)) < 0 :=
          neg_neg_of_pos (div_pos (by nlinarith [this]) hden)
        have hEq : -((∑ j, a s k j * u j s + q s k - d k * u k s) / s) / e k =
            -((∑ j, a s k j * u j s + q s k - d k * u k s) / (s*e k)) := by
          field_simp
        rw [show -du / e k =
            -((∑ j, a s k j * u j s + q s k - d k * u k s) / s) / e k by rfl]
        rw [hEq]
        exact h'
      exact hcalc
    exact (not_lt_of_ge hmaxderiv hderivneg)

end
end Landau.Sharp
