module

public import Landau.FourthMove

@[expose] public section

/-! Lyapunov estimates on a subinterval of the discrete process. -/

namespace Landau.Velocity.Walk
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000

variable {d : ℕ} {k l n : ℕ} {t s δ : ℝ}


variable {S : System d} {C T L : ℝ} [NeZero d]

theorem geometric_steps {A : ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B) (hkl : k ≤ l)
    (h : ∀ j, k ≤ j → j < l → A (j+1) ≤ B * A j) :
    A l ≤ B^(l-k) * A k := by
  induction l, hkl using Nat.le_induction with
  | base => simp
  | succ l hl ih =>
    calc
      _ ≤ B * (B^(l-k) * A k) := (h l hl l.lt_succ_self).trans
        (mul_le_mul_of_nonneg_left (ih fun j hj hj' => h j hj (by omega)) hB)
      _ = _ := by rw [show l+1-k=l-k+1 by omega,pow_succ',mul_assoc]

namespace System

theorem Growth.sample_weight (h : S.Growth C T) (x : Space d)
    (hδ : 0 ≤ δ) (hd : δ ≤ 1) (hk : k*δ ≤ T) :
    (∫ w, weight (S.sample δ x k w) ∂toss d) ≤ Real.exp ((1+3*C)*T) * weight x := by
  have he := (h.moment hδ hd hk (μ := Measure.dirac x) (integrable_dirac eNorm_lt_top)).2
  rw [← S.sample_law,integral_map (iterate_past _ _ _).meas.aemeasurable
    weight_cont.aestronglyMeasurable,integral_dirac] at he
  exact he

theorem Growth.fourth_step (h : S.Growth C T) (x : Space d)
    (hδ : 0 ≤ δ) (hd : δ ≤ 1) (hL : 0 < L) (hLT : L ≤ T)
    (hkl : k ≤ l) (hl : l*δ ≤ T) :
    (∫ w, incrementCost L (S.sample δ x k w) (S.sample δ x (l+1) w) ^ 2 ∂toss d) ≤
      (1+incrementRate C T*(δ/L))^2 *
        ∫ w, incrementCost L (S.sample δ x k w) (S.sample δ x l w) ^ 2 ∂toss d := by
  let X := S.sample δ x
  let H (w : Seed d) (u : Event d) := incrementCost L (X k w) (S.step δ l u (X l w)) ^ 2
  have hp := ((iterate_past (S.step δ) x k).mono hkl).pair (iterate_past (S.step δ) x l)
  have hb : Past l H :=
    hp.comp fun p u => incrementCost L p.1 (S.step δ l u p.2) ^ 2
  have hi : Integrable (fun w => incrementCost L (X k w) (X l w) ^ 2) (toss d) :=
    (hp.comp fun p => incrementCost L p.1 p.2 ^ 2).int
  change (∫ w, H w (w l) ∂toss d) ≤ _
  rw [hb.average,← integral_const_mul]
  refine integral_mono (hb.comp uniform).int (hi.const_mul _) ?_
  intro w
  change uniform (H w) ≤ _
  rw [uniform_pair]
  apply uniform_le
  intro a
  exact fourth_growth h.nonneg hL hLT (X l w) (S.drift (X l w))
    (S.noise a (l*δ) (X l w)) (X k w) hδ hd (h.drift_bound _)
    (h.noise_bound a _ ⟨by positivity,hl⟩ _)

theorem Growth.fourth_iterate (h : S.Growth C T) (x : Space d)
    (hδ : 0 ≤ δ) (hd : δ ≤ 1) (hL : 0 < L) (hLT : L ≤ T)
    (hkl : k ≤ l) (hl : l*δ ≤ T) (hlen : l*δ - k*δ ≤ L) :
    (∫ w, incrementCost L (S.sample δ x k w) (S.sample δ x l w) ^ 2 ∂toss d) ≤
      (Real.exp (incrementRate C T))^2 * (L^2 * ∫ w, weight (S.sample δ x k w) ^ 2 ∂toss d) := by
  let X := S.sample δ x
  let A := fun i => ∫ w, incrementCost L (X k w) (X i w)^2 ∂toss d
  have hb := geometric_steps (A := A) (B := (1+incrementRate C T*(δ/L))^2)
    (sq_nonneg _) hkl (fun j hj hjl => h.fourth_step x hδ hd hL hLT hj
      ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hjl.le) hδ).trans hl))
  have he (y : Space d) : incrementCost L y y ^ 2 = L^2 * weight y ^ 2 := by
    simp [incrementCost,mul_pow,r2]
  have hk : A k = L^2 * ∫ w, weight (X k w) ^ 2 ∂toss d := by
    unfold A
    simp_rw [he]
    exact integral_const_mul _ _
  have ht : (↑(l-k):ℝ)*(δ/L) ≤ 1 := by
    rw [Nat.cast_sub hkl,← mul_div_assoc,div_le_iff₀ hL,one_mul,sub_mul]
    exact hlen
  have hc := h.nonneg
  have hp : 0 ≤ incrementRate C T := by
    have hh := hL.trans_le hLT
    unfold incrementRate
    positivity
  have hr := growth_pow hp (div_nonneg hδ hL.le) ht
  rw [mul_one] at hr
  rw [hk,← pow_mul,mul_comm 2, pow_mul] at hb
  exact hb.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hr 2)
    (mul_nonneg (sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)))

theorem Growth.weight_fourth (h : S.Growth C T) (x : Space d) (ht : 0 < T)
    (hδ : 0 ≤ δ) (hd : δ ≤ 1) (hl : l*δ ≤ T) :
    (∫ w, weight (S.sample δ x l w) ^ 2 ∂toss d) ≤
      (Real.exp (incrementRate C T))^2 * weight x ^ 2 := by
  have hu := h.fourth_iterate x hδ hd ht le_rfl (Nat.zero_le l) hl (by simpa using hl)
  have he : (∫ w, weight (S.sample δ x 0 w) ^ 2 ∂toss d) = weight x ^ 2 := by
    change (∫ _ : Seed d, weight x ^ 2 ∂toss d) = _
    simp
  rw [he,mul_left_comm] at hu
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos ht)
  rw [← integral_const_mul]
  refine le_trans ?_ hu
  have hp := iterate_past (S.step δ) x l
  refine integral_mono ((hp.comp (fun y => weight y ^ 2)).int.const_mul _)
    (hp.comp (fun y => incrementCost T x y ^ 2)).int ?_
  intro w
  change T^2 * weight (S.sample δ x l w) ^ 2 ≤ _
  rw [← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg ht.le (weight_pos _).le)
    (le_add_of_nonneg_left (r2_nonneg _)) _

end System

end
end Landau.Velocity.Walk
