module

public import Landau.SampleModel

@[expose] public section

/-! Quantitative continuity of the affine coefficients. The growth
constants are local in time and global in the state variables. -/

namespace Landau.Velocity.Walk
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000

variable {d : ℕ} {k l n : ℕ} {t s δ : ℝ}


namespace System
variable {S : System d} {C T ε : ℝ}

structure Affine (S : System d) : Prop where
  drift : Aff S.drift
  noise : ∀ a t, Aff (S.noise a t)

def coeff (S : System d) : Option (Channel d) → ℝ → Space d → Space d
  | none, _ => S.drift
  | some a, t => S.noise a t

theorem coeff_cont (S : System d) (a : Option (Channel d)) :
    Continuous (fun p : Phase d => S.coeff a p.1 p.2) := by
  cases a with
  | none => exact S.drift_smooth.continuous.comp continuous_snd
  | some a => exact S.joint a

theorem Affine.at_time (h : S.Affine) (a : Option (Channel d)) (t : ℝ) : Aff (S.coeff a t) := by
  cases a with
  | none => exact h.drift
  | some a => exact h.noise a t

theorem Affine.controlled (h : S.Affine) : S.Controlled := by
  intro T ht
  let K := Icc 0 T ×ˢ Metric.closedBall (0 : Space d) 1
  have hk : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  choose B hB using fun a => hk.exists_bound_of_continuousOn
    (smooth_r2.continuous.comp (S.coeff_cont a)).continuousOn
  let C := ∑ a, |B a|
  have hp : 0 ≤ C := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hu (a : Option (Channel d)) (t : ℝ) (ht : t ∈ Icc 0 T) (x : Space d) (hx : ‖x‖ ≤ 1) :
      r2 (S.coeff a t x) ≤ C := by
    calc
      _ ≤ |r2 (S.coeff a t x)| := le_abs_self _
      _ ≤ B a := hB a (t,x) ⟨ht,by simpa using hx⟩
      _ ≤ |B a| := le_abs_self _
      _ ≤ _ := Finset.single_le_sum (f := fun b => |B b|) (fun _ _ => abs_nonneg _)
          (Finset.mem_univ a)
  exact ⟨8*C,by positivity,(h.at_time none 0).growth (hu none 0 ⟨le_rfl,ht⟩),
    fun a t ht => (h.at_time (some a) t).growth (hu (some a) t ht)⟩

theorem coeff_local (S : System d) (T : ℝ) (a : Option (Channel d)) (he : 0 < ε) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, |t-s| ≤ r →
      ∀ x : Space d, ‖x‖ ≤ 1 → r2 (S.coeff a t x - S.coeff a s x) ≤ ε := by
  let f := fun p : ℝ × Phase d => r2 (S.coeff a p.1 p.2.2 - S.coeff a p.2.1 p.2.2)
  have hf : Continuous f := smooth_r2.continuous.comp
    (((S.coeff_cont a).comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))).sub
      ((S.coeff_cont a).comp continuous_snd))
  obtain ⟨b,hb,hu⟩ := compact_modulus (isCompact_Icc (a := 0) (b := T))
    (isCompact_Icc.prod (isCompact_closedBall (0 : Space d) 1)) hf he
  filter_upwards [Ioo_mem_nhdsGT hb] with r hr
  intro s hs t ht hst x hx
  have hh := hu t ht s hs (by rw [Real.dist_eq]; exact hst.trans_lt hr.2)
    (s,x) ⟨hs,by simpa using hx⟩
  have hz : f (s,s,x) = 0 := by simp [f,r2]
  rw [hz,sub_zero] at hh
  exact (le_abs_self _).trans hh

def lipRate (d : ℕ) (C : ℝ) := 8 * (C * (1+d))

theorem Growth.unit (h : S.Growth C T) (a : Option (Channel d)) (ht : t ∈ Icc 0 T)
    (x : Space d) (hx : ‖x‖ ≤ 1) : r2 (S.coeff a t x) ≤ C * (1+d) := by
  have hb : r2 (S.coeff a t x) ≤ C * weight x := by
    cases a with
    | none => exact h.drift_bound x
    | some a => exact h.noise_bound a t ht x
  apply hb.trans
  refine mul_le_mul_of_nonneg_left (add_le_add_right ?_ _) h.nonneg
  exact (r2_norm x).trans (mul_le_of_le_one_right (Nat.cast_nonneg _) (by
    simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) hx 2))

theorem Affine.variation (h : S.Affine) (hg : S.Growth C T) (he : 0 < ε) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ a : Option (Channel d), ∀ s ∈ Icc 0 T,
      ∀ t ∈ Icc 0 T, |t-s| ≤ r → ∀ x y,
      r2 (S.coeff a t x - S.coeff a s y) ≤ lipRate d C * r2 (x-y) + ε * weight y := by
  apply eventually_all.mpr
  intro a
  filter_upwards [S.coeff_local T a (show 0 < ε/16 by positivity)] with r hr
  intro s hs t ht hst x y
  have hl := (h.at_time a t).lip (hg.unit a ht) x y
  have hb := ((h.at_time a t).sub (h.at_time a s)).growth (hr s hs t ht hst) y
  have hu := r2_triangle (S.coeff a t x - S.coeff a t y) (S.coeff a t y - S.coeff a s y)
  rw [sub_add_sub_cancel] at hu
  unfold lipRate
  linarith only [hu,hl,hb]

end System

end
end Landau.Velocity.Walk
