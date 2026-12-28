module
public import Sharp.PeakConvex28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Peak

open Landau.Velocity.Atom Landau.Dynamics

variable {m : ℕ} {A : Cloud (Fin m) d}


variable {τ : ℕ → ℝ} {ξ : ℕ → Curve d} {H : ℝ → ℝ} {D : ℝ}

theorem mono_flow (hv : MomentFlow ν) (ha : 0 < a) (hab : a < b) :
    entropyAt ν b ≤ entropyAt ν a := by
  have hp : 0 ≤ dissipationAt ν b := ENNReal.toReal_nonneg
  exact sub_nonneg.mp ((mul_nonneg (sub_nonneg.mpr hab.le) hp).trans
    (Moving.budget_drop hv ha hab))

/-- Pointwise convergence of entropies also works at moving times. -/
theorem moving_entropy (hξ : ∀ n, MomentFlow (ξ n)) (ht : 0 < t)
    (hτ : Tendsto τ atTop (𝓝 t)) (hc : ContinuousAt H t)
    (hH : ∀ a, 0 < a → Tendsto (fun n => entropyAt (ξ n) a) atTop (𝓝 (H a))) :
    Tendsto (fun n => entropyAt (ξ n) (τ n)) atTop (𝓝 (H t)) := by
  apply tendsto_order.2
  constructor
  · intro c h
    obtain ⟨b,htb,hb⟩ := (Eventually.and (self_mem_nhdsWithin : ∀ᶠ b in 𝓝[>] t, t < b)
      (hc.continuousWithinAt.eventually (lt_mem_nhds h))).exists
    filter_upwards [hτ.eventually (lt_mem_nhds ht),hτ.eventually (gt_mem_nhds htb),
      (hH b (ht.trans htb)).eventually (lt_mem_nhds hb)] with n h₁ h₂ h₃
    exact lt_of_lt_of_le h₃ (mono_flow (hξ n) h₁ h₂)
  · intro c h
    obtain ⟨a,hat,ha,hh⟩ := (Eventually.and (self_mem_nhdsWithin : ∀ᶠ a in 𝓝[<] t, a < t)
      (Eventually.and (mem_nhdsWithin_of_mem_nhds (lt_mem_nhds ht) : ∀ᶠ a in 𝓝[<] t, 0 < a)
        (hc.continuousWithinAt.eventually (gt_mem_nhds h)))).exists
    filter_upwards [hτ.eventually (lt_mem_nhds hat),(hH a ha).eventually (gt_mem_nhds hh)]
      with n h₁ h₂
    exact lt_of_le_of_lt (mono_flow (hξ n) ha h₁) h₂

/-- The dissipation is squeezed by two secants. Their endpoints do
not require any time regularity uniform in the approximating flows. -/
theorem pass_flow (hξ : ∀ n, MomentFlow (ξ n)) (ht : 0 < t)
    (hτ : Tendsto τ atTop (𝓝 t)) (hc : HasDerivAt H D t)
    (hH : ∀ a, 0 < a → Tendsto (fun n => entropyAt (ξ n) a) atTop (𝓝 (H a))) :
    Tendsto (fun n => dissipationAt (ξ n) (τ n)) atTop (𝓝 (-D)) := by
  have hτH := moving_entropy hξ ht hτ hc.continuousAt hH
  apply tendsto_order.2
  constructor
  · intro c h
    have hs := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp
      hc.hasDerivWithinAt
    obtain ⟨b,htb,hb⟩ := (Eventually.and (self_mem_nhdsWithin : ∀ᶠ b in 𝓝[>] t, t < b)
      (hs.neg.eventually (lt_mem_nhds h))).exists
    have hb' : c < (H t - H b) / (b-t) := by
      change c < -slope H t b at hb
      rwa [slope_def_field,← neg_div,neg_sub] at hb
    have hu := (hτH.sub (hH b (ht.trans htb))).div (tendsto_const_nhds.sub hτ)
      (sub_ne_zero.mpr htb.ne')
    filter_upwards [hτ.eventually (lt_mem_nhds ht),hτ.eventually (gt_mem_nhds htb),
      hu.eventually (lt_mem_nhds hb')] with n hp hn hk
    exact lt_of_lt_of_le hk ((div_le_iff₀ (sub_pos.mpr hn)).mpr
      ((upper_flow (hξ n) hp hn).trans_eq (mul_comm _ _)))
  · intro c h
    have hs := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Iio).mp
      hc.hasDerivWithinAt
    obtain ⟨a,hat,ha,hh⟩ := (Eventually.and (self_mem_nhdsWithin : ∀ᶠ a in 𝓝[<] t, a < t)
      (Eventually.and (mem_nhdsWithin_of_mem_nhds (lt_mem_nhds ht) : ∀ᶠ a in 𝓝[<] t, 0 < a)
        (hs.neg.eventually (gt_mem_nhds h)))).exists
    have ha' : (H a - H t) / (t-a) < c := by
      change -slope H t a < c at hh
      rwa [slope_comm,slope_def_field,← neg_div,neg_sub] at hh
    have hu := ((hH a ha).sub hτH).div (hτ.sub_const a) (sub_ne_zero.mpr hat.ne')
    filter_upwards [hτ.eventually (lt_mem_nhds hat),hu.eventually (gt_mem_nhds ha')]
      with n hn hk
    exact lt_of_le_of_lt ((le_div_iff₀ (sub_pos.mpr hn)).mpr
      ((mul_comm _ _).trans_le (Moving.budget_drop (hξ n) ha hn))) hk

#print axioms pass_flow

end Peak

end
end Landau.Sharp
