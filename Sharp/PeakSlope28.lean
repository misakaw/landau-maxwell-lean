module
public import Sharp.MovingDrop28
public import Sharp.SmallWitness28
public import Sharp.Supremum
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option linter.style.haveILetI false

variable {d : ℕ} [NeZero d]

namespace Peak

theorem upper_drop (hd : 2 ≤ d) (E : Experiment d)
    (ρ : ℕ → Measure (Space d)) (hs : ∀ n, Standard (ρ n))
    (H : ℝ → ℝ)
    (hH : ∀ a, 0 < a → Tendsto (fun n => entropyAt (E.pathLaw (ρ n)) a)
      atTop (𝓝 (H a)))
    {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    H a - H b ≤ (b-a) * (Twin.bestConstant d / (Real.exp (2*a)-1)) := by
  have hsup : BddAbove (scaledSupremum d '' Ioi (0:ℝ)) := by
    refine ⟨Improved.bound d, ?_⟩
    rintro _ ⟨r, hr, rfl⟩
    exact Improved.all_times hd hr
  have hden : 0 < Real.exp (2*a)-1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr (by linarith))
  have hdrop (n : ℕ) : entropyAt (E.pathLaw (ρ n)) a -
      entropyAt (E.pathLaw (ρ n)) b ≤
      (b-a) * (Twin.bestConstant d / (Real.exp (2*a)-1)) := by
    letI : IsProbabilityMeasure (ρ n) := (hs n).prob
    have hv := (E.velocity_solution (hs n) hd).1
    have hw := hv.toNormalizedWeak.toWeak
    have hn := (hv.normal 0 le_rfl).normalized
    have hm := (hw.production_antitone (static_estimate hd) hn).mono
      (show Icc a b ⊆ Ioi 0 from fun _ h => ha.trans_le h.1)
    have hi : IntegrableOn (dissipationAt (E.pathLaw (ρ n))) (Icc a b) :=
      hm.integrableOn_isCompact isCompact_Icc
    have hc : IntegrableOn (fun _ => dissipationAt (E.pathLaw (ρ n)) a) (Icc a b) :=
      continuousOn_const.integrableOn_Icc
    have hconst : (∫ _ in Icc a b, dissipationAt (E.pathLaw (ρ n)) a) =
        (b-a) * dissipationAt (E.pathLaw (ρ n)) a := by
      rw [setIntegral_const, Real.volume_real_Icc_of_le hab.le, smul_eq_mul]
    have hcap : ScaledD (E.pathLaw (ρ n)) a ≤ Twin.bestConstant d := by
      exact (Small.atomic_upper E hd ha (hs n)).trans
        (le_csSup hsup ⟨a, ha, rfl⟩)
    have hDcap : dissipationAt (E.pathLaw (ρ n)) a ≤
        Twin.bestConstant d / (Real.exp (2*a)-1) := by
      unfold ScaledD at hcap
      rw [le_div_iff₀ hden]
      nlinarith [hcap]
    rw [hw.entropy_balance (static_estimate hd) hn ha hab]
    calc
      (∫ x in Icc a b, dissipationAt (E.pathLaw (ρ n)) x) ≤
          ∫ x in Icc a b, dissipationAt (E.pathLaw (ρ n)) a :=
        setIntegral_mono_on hi hc measurableSet_Icc (fun x hx =>
          hm (left_mem_Icc.mpr hab.le) hx hx.1)
      _ = (b-a) * dissipationAt (E.pathLaw (ρ n)) a := hconst
      _ ≤ (b-a) * (Twin.bestConstant d / (Real.exp (2*a)-1)) :=
        mul_le_mul_of_nonneg_left hDcap (sub_nonneg.mpr hab.le)
  have hlim : Tendsto (fun n => entropyAt (E.pathLaw (ρ n)) a -
      entropyAt (E.pathLaw (ρ n)) b) atTop (𝓝 (H a - H b)) :=
    (hH a ha).sub (hH b (lt_trans ha hab))
  exact le_of_tendsto hlim (Eventually.of_forall hdrop)

theorem entropy_mono
    (hd : 2 ≤ d) (E : Experiment d) (ρ : ℕ → Measure (Space d))
    (hs : ∀ n, Standard (ρ n))
    (H : ℝ → ℝ)
    (hH : ∀ a, 0 < a → Tendsto (fun n => entropyAt (E.pathLaw (ρ n)) a)
      atTop (𝓝 (H a)))
    {a b : ℝ} (ha : 0 < a) (hab : a < b) : H b ≤ H a := by
  have hnonneg (n : ℕ) :
      0 ≤ entropyAt (E.pathLaw (ρ n)) a - entropyAt (E.pathLaw (ρ n)) b := by
    letI : IsProbabilityMeasure (ρ n) := (hs n).prob
    have hv := (E.velocity_solution (hs n) hd).1
    have hw := hv.toNormalizedWeak.toWeak
    have hn := (hv.normal 0 le_rfl).normalized
    have hm := (hw.production_antitone (static_estimate hd) hn).mono
      (show Icc a b ⊆ Ioi 0 from fun _ h => ha.trans_le h.1)
    have hi : IntegrableOn (dissipationAt (E.pathLaw (ρ n))) (Icc a b) :=
      hm.integrableOn_isCompact isCompact_Icc
    rw [hw.entropy_balance (static_estimate hd) hn ha hab]
    exact setIntegral_nonneg measurableSet_Icc fun x hx =>
      ENNReal.toReal_nonneg
  have hlim : Tendsto (fun n => entropyAt (E.pathLaw (ρ n)) a -
      entropyAt (E.pathLaw (ρ n)) b) atTop (𝓝 (H a - H b)) :=
    (hH a ha).sub (hH b (lt_trans ha hab))
  have hle : 0 ≤ H a - H b := ge_of_tendsto hlim (Eventually.of_forall hnonneg)
  linarith

theorem lower_drop
    (hd : 2 ≤ d) (E : Experiment d) {t : ℝ} (ht : 0 < t)
    (τ : ℕ → ℝ) (ρ : ℕ → Measure (Space d))
    (hτ : Tendsto τ atTop (𝓝 t)) (hs : ∀ n, 0 < τ n ∧ Standard (ρ n))
    (hbest : Tendsto (fun n => ScaledD (E.pathLaw (ρ n)) (τ n))
      atTop (𝓝 (Twin.bestConstant d)) )
    (H : ℝ → ℝ)
    (hH : ∀ a, 0 < a → Tendsto (fun n => entropyAt (E.pathLaw (ρ n)) a)
      atTop (𝓝 (H a)))
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hbt : b < t) :
    (b-a) * (Twin.bestConstant d / (Real.exp (2*t)-1)) ≤ H a - H b := by
  have hdenT : 0 < Real.exp (2*t)-1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos (by norm_num) ht))
  have hτgt : ∀ᶠ n in atTop, b < τ n := hτ.eventually (Ioi_mem_nhds hbt)
  have hF : Tendsto (fun n => (b-a) *
      (ScaledD (E.pathLaw (ρ n)) (τ n) / (Real.exp (2*τ n)-1))) atTop
      (𝓝 ((b-a) * (Twin.bestConstant d / (Real.exp (2*t)-1)))) := by
    have hexp : Tendsto (fun n => Real.exp (2*τ n)-1) atTop
        (𝓝 (Real.exp (2*t)-1)) :=
      (Real.continuous_exp.continuousAt.tendsto.comp (hτ.const_mul 2)).sub_const 1
    exact (hbest.div hexp hdenT.ne').const_mul (b-a)
  have hdrop : Tendsto (fun n => entropyAt (E.pathLaw (ρ n)) a -
      entropyAt (E.pathLaw (ρ n)) b) atTop (𝓝 (H a-H b)) :=
    (hH a ha).sub (hH b (lt_trans ha hab))
  have hpoint n (hn : b < τ n) :
      (b-a) * (ScaledD (E.pathLaw (ρ n)) (τ n) /
        (Real.exp (2*τ n)-1)) ≤
        entropyAt (E.pathLaw (ρ n)) a - entropyAt (E.pathLaw (ρ n)) b := by
    letI : IsProbabilityMeasure (ρ n) := (hs n).2.prob
    have hv := (E.velocity_solution (hs n).2 hd).1
    have hdb : dissipationAt (E.pathLaw (ρ n)) (τ n) ≤
        dissipationAt (E.pathLaw (ρ n)) b := by
      have hw := hv.toNormalizedWeak.toWeak
      have hnorm := (hv.normal 0 le_rfl).normalized
      have hm := (hw.production_antitone (static_estimate hd) hnorm).mono
        (show Icc b (τ n) ⊆ Ioi 0 from fun _ h => (lt_trans ha hab).trans_le h.1)
      exact hm ⟨le_rfl, hn.le⟩ ⟨hn.le, le_rfl⟩ hn.le
    have hbdrop := Moving.budget_drop hv ha hab
    have hden : 0 < Real.exp (2*τ n)-1 :=
      sub_pos.mpr (Real.one_lt_exp_iff.mpr (by linarith [(hs n).1]))
    have hscaled :
        ScaledD (E.pathLaw (ρ n)) (τ n) /
          (Real.exp (2*τ n)-1) = dissipationAt (E.pathLaw (ρ n)) (τ n) := by
      unfold ScaledD
      field_simp
    rw [hscaled]
    exact le_trans (mul_le_mul_of_nonneg_left hdb (sub_nonneg.mpr hab.le)) hbdrop
  have hlimle : (b-a) * (Twin.bestConstant d / (Real.exp (2*t)-1)) ≤ H a-H b := by
    have hdiff := hF.sub hdrop
    have hz : (b-a) * (Twin.bestConstant d / (Real.exp (2*t)-1)) - (H a-H b) ≤ 0 :=
      le_of_tendsto hdiff (hτgt.mono fun n hn => sub_nonpos.mpr (hpoint n hn))
    linarith
  exact hlimle

theorem best_slope
    (hd : 2 ≤ d) (E : Experiment d) {t : ℝ} (ht : 0 < t)
    (τ : ℕ → ℝ) (ρ : ℕ → Measure (Space d))
    (hτ : Tendsto τ atTop (𝓝 t)) (hs : ∀ n, 0 < τ n ∧ Standard (ρ n))
    (hbest : Tendsto (fun n => ScaledD (E.pathLaw (ρ n)) (τ n))
      atTop (𝓝 (Twin.bestConstant d)))
    (H : ℝ → ℝ)
    (hH : ∀ a, 0 < a → Tendsto (fun n => entropyAt (E.pathLaw (ρ n)) a)
      atTop (𝓝 (H a))) :
    Tendsto (fun a => (Real.exp (2*t)-1) * (H a - H t) / (t-a))
      (𝓝[<] t) (𝓝 (Twin.bestConstant d)) := by
  let C : ℝ := Twin.bestConstant d
  have hdenT : 0 < Real.exp (2*t)-1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr (by linarith [ht]))
  have hCnonneg : 0 ≤ C := by
    have hlow := (Twin.proposition_eight hd).1
    dsimp [C]
    linarith
  have hid : Tendsto (id : ℝ → ℝ) (𝓝[<] t) (𝓝 t) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hG : Tendsto (fun a : ℝ =>
      (Real.exp (2*t)-1) * C / (Real.exp (2*a)-1))
      (𝓝[<] t) (𝓝 C) := by
    have hexp : Tendsto (fun a : ℝ => Real.exp (2*a)-1)
        (𝓝[<] t) (𝓝 (Real.exp (2*t)-1)) :=
      (Real.continuous_exp.continuousAt.tendsto.comp (hid.const_mul 2)).sub_const 1
    have hnum : Tendsto (fun _ : ℝ => (Real.exp (2*t)-1) * C)
        (𝓝[<] t) (𝓝 ((Real.exp (2*t)-1) * C)) := tendsto_const_nhds
    have h := hnum.div hexp hdenT.ne'
    convert h using 1; field_simp [hdenT.ne']
  have hpos : ∀ᶠ a in 𝓝[<] t, 0 < a := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ht)] with a ha
    exact ha
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hG ?_ ?_
  · filter_upwards [hpos, self_mem_nhdsWithin] with a ha hat
    have hmono := entropy_mono hd E ρ (fun n => (hs n).2) H hH ha hat
    have hnear : ∀ᶠ b in 𝓝[<] t, a < b := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hat)] with b hb
      exact hb
    have hFb : Tendsto (fun b : ℝ => (b-a) * (C/(Real.exp (2*t)-1)))
        (𝓝[<] t) (𝓝 ((t-a) * (C/(Real.exp (2*t)-1)))) :=
      (hid.sub_const a).mul_const (C/(Real.exp (2*t)-1))
    have hbound : (t-a) * (C/(Real.exp (2*t)-1)) ≤ H a-H t := by
      apply le_of_tendsto hFb
      filter_upwards [hnear, self_mem_nhdsWithin] with b hab hbt
      have hdrop := lower_drop hd E ht τ ρ hτ hs hbest H hH ha hab hbt
      have hmono' := entropy_mono hd E ρ (fun n => (hs n).2) H hH
        (lt_trans ha hab) hbt
      exact hdrop.trans (sub_le_sub_left hmono' (H a))
    apply (le_div_iff₀ (sub_pos.mpr hat)).2
    have hmul := mul_le_mul_of_nonneg_right hbound hdenT.le
    have hmul' : (t-a) * C ≤ (H a-H t) * (Real.exp (2*t)-1) := by
      calc
        (t-a) * C = ((t-a) * (C / (Real.exp (2*t)-1))) *
            (Real.exp (2*t)-1) := by
          calc
            (t-a) * C = (t-a) * ((C / (Real.exp (2*t)-1)) *
                (Real.exp (2*t)-1)) := by rw [div_mul_cancel₀ _ hdenT.ne']
            _ = ((t-a) * (C / (Real.exp (2*t)-1))) *
                (Real.exp (2*t)-1) := by rw [mul_assoc]
        _ ≤ (H a-H t) * (Real.exp (2*t)-1) := hmul
    simpa [C, mul_comm] using hmul'
  · filter_upwards [hpos, self_mem_nhdsWithin] with a ha hat
    have hupper := upper_drop hd E ρ (fun n => (hs n).2) H hH ha hat
    have hdena : 0 < Real.exp (2*a)-1 :=
      sub_pos.mpr (Real.one_lt_exp_iff.mpr (by linarith))
    apply (div_le_iff₀ (sub_pos.mpr hat)).2
    have hmul := mul_le_mul_of_nonneg_left hupper hdenT.le
    field_simp [hdena.ne'] at hmul ⊢
    nlinarith [hmul]

end Peak
end
end Landau.Sharp
