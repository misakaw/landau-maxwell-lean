module
public import Sharp.Cutoff
public import Sharp.SmallWitness28
public import Sharp.Supremum
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
open Landau.Dynamics
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option linter.style.haveILetI false

/-- The slice continuation barrier holds at every level above the baseline. -/
theorem slice_continue_level {d : ℕ} {ν : Curve d} {a b K : ℝ}
    (hv : MomentFlow ν) (ha : 0 < a) (hab : a ≤ b)
    (hbase : (d:ℝ)+1 ≤ K) (hi : ScaledD ν a ≤ K)
    (hc : ∀ x ∈ Icc a b, ∀ n,
      Regular (flowLog ν (regR n) (regS n) x) →
        sliceCost ν n x ≤ 1+1/(d:ℝ)) :
    ScaledD ν b ≤ K := by
  have hd := hv.dim
  have hp : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hb : 0 < b := ha.trans_le hab
  by_contra hnot
  have hgap : 0 < ScaledD ν b - K := sub_pos.mpr (lt_of_not_ge hnot)
  let ε := (ScaledD ν b - K)/2
  have hε : 0 < ε := by dsimp [ε]; positivity
  let C := K+ε
  have hstartLim : scale a * (ScaledD ν a-C) < 0 := by
    have hs := (scale_range ha).1
    dsimp [C, ε]
    nlinarith [mul_pos hs hε]
  have hstartEventually : ∀ᶠ n : ℕ in atTop,
      scaledGap C (along (flowCoeff ν (regR n) (regS n))
        (flowLog ν (regR n) (regS n))) a ≤ 0 := by
    filter_upwards [(scaled_limit hv ha C).eventually (Iio_mem_nhds hstartLim)] with n hn
    exact hn.le
  have hterminalEventually : ∀ᶠ n : ℕ in atTop,
      scaledGap C (along (flowCoeff ν (regR n) (regS n))
        (flowLog ν (regR n) (regS n))) b ≤ 0 := by
    filter_upwards [hstartEventually] with n hn
    let M := flowCoeff ν (regR n) (regS n)
    let U := flowLog ν (regR n) (regS n)
    have hf := hv.smoothed (b := b) (rescaling_reg n) ha.le
    have hrate := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
      (hf.rate_integrable hab)
    apply positive_scaled hab (along M U) (rate M U) hrate
      (fun x hx => hf.balance hx) hn
    apply (ae_restrict_iff' measurableSet_Icc).mp
    filter_upwards [hf.regular_ae hab,
      (volume.restrict (Icc a b)).ae_ne a,
      (volume.restrict (Icc a b)).ae_ne b,
      ae_restrict_mem measurableSet_Icc] with x hreg hxa hxb hx hpos
    have hx0 : 0 < x := ha.trans_le hx.1
    have hscale := (scale_range hx0).1
    have hvalue : (d:ℝ)+1 < sliceValue ν n x := by
      have hprod : C < (Real.exp (2*x)-1)*along M U x := by
        have hgap' : 0 < (Real.exp (2*x)-1)*along M U x-C := by
          by_contra hnot
          have hle : (Real.exp (2*x)-1)*along M U x-C ≤ 0 := le_of_not_gt hnot
          exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hscale.le hle))
            (by simpa [scaledGap] using hpos)
        linarith
      dsimp [sliceValue, M, U]
      dsimp [C] at hprod
      linarith
    have hsquare : 1/(d:ℝ) ≤ (sliceValue ν n x-(d:ℝ))^2/(d:ℝ) := by
      have hsq : 1 ≤ (sliceValue ν n x-(d:ℝ))^2 := by
        nlinarith [sq_nonneg (sliceValue ν n x-(d:ℝ)-1)]
      exact (div_le_div_of_nonneg_right hsq hp.le)
    have hcost := hc x hx n hreg
    unfold sliceCost sliceValue at hcost hsquare hvalue
    dsimp [M, U] at hcost hsquare hvalue ⊢
    linarith
  have hlim := le_of_tendsto (scaled_limit hv hb C) hterminalEventually
  have hbound : ScaledD ν b ≤ C := by
    apply le_of_not_gt
    intro hgt
    exact (not_lt_of_ge hlim) (mul_pos (scale_range hb).1 (sub_pos.mpr hgt))
  dsimp [C, ε] at hbound
  linarith

/-- Cutoff continuation at an arbitrary level above the baseline. -/
theorem cutoff_continue_level {d : ℕ} {ν : Curve d} {a b K : ℝ}
    (hw : Weak ν) (hn : Normalized (ν 0)) (hs : 13/16 ≤ scale a) (hab : a ≤ b)
    (hbase : (d:ℝ)+1 ≤ K) (hi : ScaledD ν a ≤ K) : ScaledD ν b ≤ K := by
  have ha := cutoff_pos.trans_le (scale_order.mp (scale_cutoff.le.trans hs))
  obtain ⟨P,_,hp,hP⟩ := hn.axes
  have hv := P.standard_path zero_lt_one hw hP
  rw [ScaledD,← (hw.frame_at (static_estimate hw.dim) hn hp ha).2] at hi
  rw [ScaledD,← (hw.frame_at (static_estimate hw.dim) hn hp (ha.trans_le hab)).2]
  apply slice_continue_level hv ha hab hbase hi
  intro x hx n hr
  exact cv_cost hv (ha.trans_le hx.1) n hr (hs.trans (scale_order.mpr hx.1))

/-- If the global sharp constant is strictly above the short-time value,
near-maximizing atomic data occur at a positive time before the cutoff. -/
theorem maximizing_times {d : ℕ} [NeZero d] (E : Experiment d) (hd : 2 ≤ d)
    (hshort : Tendsto (scaledSupremum d) (𝓝[>] (0:ℝ)) (𝓝 ((d:ℝ)+1)))
    (hbest : (d:ℝ)+1 < Twin.bestConstant d) :
    ∃ (t : ℝ) (τ : ℕ → ℝ) (ρ : ℕ → Measure (Space d)),
      0 < t ∧ scale t ≤ 13/16 ∧ Tendsto τ atTop (𝓝 t) ∧
      (∀ n, 0 < τ n ∧ Standard (ρ n) ∧ FewAtoms (ρ n)) ∧
      Tendsto (fun n => ScaledD (E.pathLaw (ρ n)) (τ n)) atTop
        (𝓝 (Twin.bestConstant d)) := by
  let B : ℝ := ((d:ℝ)+1+Twin.bestConstant d)/2
  let gap : ℝ := Twin.bestConstant d-B
  let C : ℕ → ℝ := fun n => Twin.bestConstant d-gap/((n:ℝ)+1)
  have hbase : (d:ℝ)+1 < B := by
    dsimp [B]
    linarith
  have hgap : 0 < gap := by dsimp [gap,B]; linarith
  have hCbase (n : ℕ) : (d:ℝ)+1 < C n := by
    have hn : (1:ℝ) ≤ (n:ℝ)+1 := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
    have hfrac : gap/((n:ℝ)+1) ≤ gap := by
      rw [div_le_iff₀ (by positivity : (0:ℝ)<(n:ℝ)+1)]
      nlinarith
    dsimp [C]
    linarith [hbase,hfrac]
  have hBC (n : ℕ) : B ≤ C n := by
    have hn : (1:ℝ) ≤ (n:ℝ)+1 := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
    have hfrac : gap/((n:ℝ)+1) ≤ gap := by
      rw [div_le_iff₀ (by positivity : (0:ℝ)<(n:ℝ)+1)]
      nlinarith
    dsimp [C,gap]
    linarith
  have hCbest (n : ℕ) : C n < Twin.bestConstant d := by
    have hn : 0 < (n:ℝ)+1 := by positivity
    dsimp [C,gap]
    exact sub_lt_self _ (div_pos hgap hn)
  have hCconv : Tendsto C atTop (𝓝 (Twin.bestConstant d)) := by
    have hden : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop := by
      apply tendsto_atTop_mono (fun n => le_add_of_nonneg_right (by norm_num : (0:ℝ)≤1))
      exact tendsto_natCast_atTop_atTop
    have hrec : Tendsto (fun n : ℕ => 1/((n:ℝ)+1)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, one_div] using (tendsto_inv_atTop_zero.comp hden)
    have hrecGap : Tendsto (fun n : ℕ => gap/((n:ℝ)+1)) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv, one_mul, mul_zero] using hrec.const_mul gap
    have hsub : Tendsto (fun n : ℕ => Twin.bestConstant d-gap/((n:ℝ)+1)) atTop
        (𝓝 (Twin.bestConstant d)) := by
      simpa only [sub_zero] using
        (tendsto_const_nhds (x := Twin.bestConstant d)).sub hrecGap
    simpa only [C] using hsub
  have hS : BddAbove (scaledSupremum d '' Ioi (0:ℝ)) := by
    refine ⟨Improved.bound d,?_⟩
    rintro _ ⟨u,hu,rfl⟩
    exact Improved.all_times hd hu
  have htime : ∀ n, ∃ u, 0 < u ∧ C n < scaledSupremum d u := by
    intro n
    have hCbest' := hCbest n
    change C n < sSup (scaledSupremum d '' Ioi (0:ℝ)) at hCbest'
    by_contra hnone
    have hall : ∀ y ∈ scaledSupremum d '' Ioi (0:ℝ), y ≤ C n := by
      intro y hy
      by_contra hy'
      push Not at hy'
      obtain ⟨u,hu,rfl⟩ := hy
      exact hnone ⟨u,hu,hy'⟩
    have hsup : sSup (scaledSupremum d '' Ioi (0:ℝ)) ≤ C n := by
      apply csSup_le
      · exact ⟨scaledSupremum d 1,⟨1,zero_lt_one,rfl⟩⟩
      · exact hall
    exact (not_lt_of_ge hsup) hCbest'
  choose σ hσpos hσval using htime
  have hchooseWitness : ∀ n, ∃ ρ : Measure (Space d), Standard ρ ∧ FewAtoms ρ ∧
      C n < ScaledD (E.pathLaw ρ) (σ n) := by
    intro n
    obtain ⟨_,ρ,hs,hf,_,_,hval⟩ :=
      Small.atomic_excess E hd (hσpos n) (hCbase n) (hσval n)
    exact ⟨ρ,hs,hf,hval⟩
  choose ρ hρstandard hρfew hρvalue using hchooseWitness
  let τ : ℕ → ℝ := fun n => min (σ n) cutoffTime
  have hτpos (n : ℕ) : 0 < τ n := lt_min (hσpos n) cutoff_pos
  have hτscale (n : ℕ) : scale (τ n) ≤ 13/16 := by
    have hle : τ n ≤ cutoffTime := min_le_right _ _
    exact (scale_order.mpr hle).trans_eq scale_cutoff
  have hρτvalue (n : ℕ) : C n < ScaledD (E.pathLaw (ρ n)) (τ n) := by
    by_cases hle : σ n ≤ cutoffTime
    · have heq : τ n = σ n := min_eq_left hle
      rw [heq]
      exact hρvalue n
    · have hlate : cutoffTime < σ n := lt_of_not_ge hle
      have hbad : C n < ScaledD (E.pathLaw (ρ n)) (σ n) := hρvalue n
      have hcut : C n < ScaledD (E.pathLaw (ρ n)) cutoffTime := by
        by_contra hnot
        have hi : ScaledD (E.pathLaw (ρ n)) cutoffTime ≤ C n := le_of_not_gt hnot
        have hs := hρstandard n
        have hprob := hs.prob
        letI : IsProbabilityMeasure (ρ n) := hprob
        have hv := (E.velocity_solution hs hd).1
        have hcont := cutoff_continue_level hv.toNormalizedWeak.toWeak
          (hv.normal 0 le_rfl).normalized scale_cutoff.ge hlate.le (hCbase n).le hi
        exact (not_lt_of_ge hcont) hbad
      have hτeq : τ n = cutoffTime := min_eq_right (le_of_lt hlate)
      rw [hτeq]
      exact hcut
  have hτupper (n : ℕ) : τ n ≤ cutoffTime := min_le_right _ _
  have hcompact : IsCompact (Icc (0:ℝ) cutoffTime) := isCompact_Icc
  obtain ⟨t,htmem,φ,hφ,hτlim⟩ := hcompact.tendsto_subseq
    (fun n => ⟨le_of_lt (hτpos n),hτupper n⟩)
  have hτφpos (n : ℕ) : 0 < τ (φ n) := hτpos (φ n)
  have hτvalue (n : ℕ) : C n < scaledSupremum d (τ n) :=
    (hρτvalue n).trans_le (Small.atomic_upper E hd (hτpos n) (hρstandard n))
  have hnotzero : t ≠ 0 := by
    intro htzero
    have hτlim0 : Tendsto (τ ∘ φ) atTop (𝓝 (0:ℝ)) := by simpa [htzero] using hτlim
    have hτlimwithin0 : Tendsto (τ ∘ φ) atTop (𝓝[>] (0:ℝ)) := by
      apply tendsto_nhdsWithin_iff.mpr
      exact ⟨hτlim0,Filter.Eventually.of_forall hτφpos⟩
    have hshortφ0 := hshort.comp hτlimwithin0
    have hnear0 : ∀ᶠ n in atTop, scaledSupremum d (τ (φ n)) < B :=
      hshortφ0.eventually (Iio_mem_nhds hbase)
    obtain ⟨n,hn⟩ := hnear0.exists
    have hlow : B < scaledSupremum d (τ (φ n)) := (hBC (φ n)).trans_lt (hτvalue (φ n))
    linarith
  have htpos : 0 < t := by
    have ht0 : 0 ≤ t := htmem.1
    exact lt_of_le_of_ne ht0 (Ne.symm hnotzero)
  have htscale : scale t ≤ 13/16 := by
    have hs := scale_order.mpr htmem.2
    exact hs.trans_eq scale_cutoff
  have hτφpositive : Tendsto (τ ∘ φ) atTop (𝓝 t) := hτlim
  have hvalues : Tendsto (fun n => ScaledD (E.pathLaw (ρ (φ n))) (τ (φ n)))
      atTop (𝓝 (Twin.bestConstant d)) := by
    have hup : ∀ n, ScaledD (E.pathLaw (ρ (φ n))) (τ (φ n)) ≤ Twin.bestConstant d := by
      intro n
      have ha := Small.atomic_upper E hd (hτpos (φ n)) (hρstandard (φ n))
      exact ha.trans (le_csSup hS ⟨τ (φ n),hτpos (φ n),rfl⟩)
    have hlo : ∀ n, C (φ n) < ScaledD (E.pathLaw (ρ (φ n))) (τ (φ n)) :=
      fun n => hρτvalue (φ n)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (hCconv.comp hφ.tendsto_atTop) tendsto_const_nhds ?_ ?_
    · exact Filter.Eventually.of_forall fun n => (hlo n).le
    · exact Filter.Eventually.of_forall hup
  exact ⟨t,τ ∘ φ,ρ ∘ φ,htpos,htscale,hτφpositive,
    fun n => ⟨hτpos (φ n),hρstandard (φ n),hρfew (φ n)⟩,hvalues⟩

set_option linter.unusedVariables false in
#print axioms maximizing_times

end
end Landau.Sharp
