module

public import Landau.SampleBounds

@[expose] public section

/-! Uniform control of second and fourth moments of differences, including
arbitrarily close observation times. The initial position is deterministic. -/

namespace Landau.Velocity.Walk
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000

variable {d : ℕ} {k l n : ℕ} {t s δ : ℝ}


def incrementBound (C T : ℝ) (x : Space d) :=
  (Real.exp (incrementRate C T))^4 * weight x ^ 2

theorem incrementBound_pos (C T : ℝ) (x : Space d) : 0 < incrementBound C T x :=
  mul_pos (pow_pos (Real.exp_pos _) _) (sq_pos_of_pos (weight_pos _))

def difference (S : System d) (δ : ℝ) (x : Space d) (k l : ℕ) (w : Seed d) :=
  S.sample δ x l w - S.sample δ x k w

theorem difference_past (S : System d) (δ : ℝ) (x : Space d) (hkl : k ≤ l) :
    Past l (difference S δ x k l) :=
  (((iterate_past (S.step δ) x k).mono hkl).pair (iterate_past (S.step δ) x l)).comp
    fun p => p.2 - p.1

namespace System.Growth

variable {S : System d} {C T : ℝ} [NeZero d]

theorem increment_fourth (h : S.Growth C T) (x : Space d) (hδ : 0 < δ) (hd : δ ≤ 1)
    (hkl : k ≤ l) (hl : l*δ ≤ T) :
    (∫ w, r2 (difference S δ x k l w)^2 ∂toss d) ≤
      incrementBound C T x * (l*δ-k*δ)^2 := by
  rcases hkl.eq_or_lt with he|hkl
  · subst l
    simp [difference,r2]
  have hk := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hkl.le) hδ.le
  have hp := sub_pos.mpr (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hkl) hδ)
  have hT := (sub_le_self (l*δ) (show 0 ≤ k*δ by positivity)).trans hl
  have hh := h.fourth_iterate x hδ.le hd hp hT hkl.le hl le_rfl
  let L : ℝ := l*δ-k*δ
  have hv := h.weight_fourth x (hp.trans_le hT) hδ.le hd (hk.trans hl)
  have hz : (∫ w, r2 (difference S δ x k l w)^2 ∂toss d) ≤
      ∫ w, incrementCost L (S.sample δ x k w) (S.sample δ x l w)^2 ∂toss d := by
    have hu := ((iterate_past (S.step δ) x k).mono hkl.le).pair (iterate_past (S.step δ) x l)
    refine integral_mono ((difference_past S δ x hkl.le).comp fun y => r2 y ^ 2).int
      (hu.comp (fun p => incrementCost L p.1 p.2 ^ 2)).int ?_
    intro w
    exact pow_le_pow_left₀ (r2_nonneg _) (le_add_of_nonneg_right
      (mul_nonneg hp.le (weight_pos _).le)) _
  refine hz.trans (hh.trans ?_)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv (sq_nonneg _))
    (sq_nonneg _)).trans_eq ?_
  unfold incrementBound
  ring

theorem increment_second (h : S.Growth C T) (x : Space d) (hδ : 0 < δ) (hd : δ ≤ 1)
    (hkl : k ≤ l) (hl : l*δ ≤ T) :
    (∫ w, r2 (difference S δ x k l w) ∂toss d) ≤
      (1+incrementBound C T x) * (l*δ-k*δ) := by
  rcases hkl.eq_or_lt with he|hkl
  · subst l
    simp [difference,r2]
  let L := l*δ-k*δ
  let f (w : Seed d) := r2 (difference S δ x k l w)
  have hp : 0 < L := sub_pos.mpr (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hkl) hδ)
  have hh := h.increment_fourth x hδ hd hkl.le hl
  have hf : Past l f := (difference_past S δ x hkl.le).comp r2
  have hi : Integrable (fun w => f w ^ 2) (toss d) := (hf.comp (fun y => y ^ 2)).int
  have he : (∫ w, L*f w ∂toss d) ≤ ∫ w, L^2 + f w^2 ∂toss d :=
    integral_mono (hf.int.const_mul L) ((integrable_const _).add hi) (fun w => by
      change L*f w ≤ L^2 + f w^2
      nlinarith only [sq_nonneg (L-f w),sq_nonneg (L+f w)])
  rw [integral_const_mul,integral_add (integrable_const _) hi,integral_const,
    probReal_univ,one_smul] at he
  apply le_of_mul_le_mul_left _ hp
  exact he.trans ((add_le_add_right hh _).trans_eq (by dsimp [L]; ring))

theorem increment_coord (h : S.Growth C T) (x : Space d) (hδ : 0 < δ) (hd : δ ≤ 1)
    (hkl : k ≤ l) (hl : l*δ ≤ T) (i : Fin d) :
    (∫ w, (S.sample δ x l w i-S.sample δ x k w i)^4 ∂toss d) ≤
      incrementBound C T x * (l*δ-k*δ)^2 := by
  have hp := difference_past S δ x hkl
  refine le_trans ?_ (h.increment_fourth x hδ hd hkl hl)
  refine integral_mono (hp.comp fun y => y i ^ 4).int (hp.comp fun y => r2 y ^ 2).int ?_
  intro w
  change difference S δ x k l w i ^ 4 ≤ _
  rw [show 4=2*2 by decide,pow_mul]
  exact pow_le_pow_left₀ (sq_nonneg _) (coord_sq _ _) _

end System.Growth

end
end Landau.Velocity.Walk
