module

public import Landau.Envelope

@[expose] public section

/-! Square-integrability estimates for the derivatives appearing in (20). -/

namespace Landau.Velocity
open MeasureTheory Set
open scoped ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000

variable {d : ℕ} {r s : ℝ} {ν : Curve d} {w : Space d → ℝ} {U V : Path d}

namespace Envelope

theorem square_scale (c : ℝ) (h : Squared ν r s w U) :
    Squared ν r s w (fun t x => c*U t x) :=
  (h.scale (c^2)).congr fun _ _ _ _ => (mul_pow _ _ _).symm

theorem add_square (h : Squared ν r s w U) (k : Squared ν r s w V) :
    Squared ν r s w (fun t x => U t x + V t x) :=
  (sub_square h (square_scale (-1) k)).congr fun _ _ _ _ => by ring

variable (ν : Curve d) (r : ℝ) (i j k : Fin d) (hs : 0 < s)
include hs

theorem score : Squared ν r s (fun _ => 1) (fun t => D i (flowLog ν r s t)) := by
  refine ⟨_,(score_polynomial i s).noisy hs 2,fun t _ ht x => ?_⟩
  let _ := ht.prob
  dsimp only [flowLog]
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (mix_pos x r (ν t) hs).le
    (sq_nonneg _)),one_mul]
  exact (score_conditional i (ν t) r hs).square x (score_polynomial i s) hs

theorem score_fourth : Envelope ν r s (fun _ => 1)
    (fun t x => D i (flowLog ν r s t) x ^ 4) := by
  refine ⟨_,(score_polynomial i s).noisy hs 4,fun t _ ht x => ?_⟩
  let _ := ht.prob
  dsimp only [flowLog]
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (mix_pos x r (ν t) hs).le
    (by positivity)),one_mul]
  exact (score_conditional i (ν t) r hs).fourth x (score_polynomial i s) hs

theorem relative : Squared ν r s (fun _ => 1)
    (fun t => relativeHess (flowLog ν r s t) i j) := by
  refine ⟨_,(second_polynomial i j s).noisy hs 2,fun t _ ht x => ?_⟩
  let _ := ht.prob
  dsimp only [flowLog]
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (mix_pos x r (ν t) hs).le
    (sq_nonneg _)),one_mul]
  exact (hess_conditional i j (ν t) r hs).square x (second_polynomial i j s) hs

theorem score_product : Squared ν r s (fun _ => 1)
    (fun t x => D i (flowLog ν r s t) x * D j (flowLog ν r s t) x) := by
  refine ((score_fourth ν r i hs).add (score_fourth ν r j hs)).mono ?_
  intro t _ _ x
  let p := D i (flowLog ν r s t) x
  let q := D j (flowLog ν r s t) x
  change ‖(p*q)^2‖ ≤ ‖p^4 + q^4‖
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  linarith only [sq_nonneg (p^2-q^2),sq_nonneg (p*q)]

theorem hessian : Squared ν r s (fun _ => 1)
    (fun t => D i (D j (flowLog ν r s t))) :=
  (sub_square (relative ν r i j hs) (score_product ν r i j hs)).congr
    fun _ _ _ _ => by unfold relativeHess; ring

theorem rotation : Squared ν r s momentWeight
    (fun t => rot i j (flowLog ν r s t)) :=
  sub_square (coord_square (score ν r j hs) i) (coord_square (score ν r i hs) j)

theorem mixed : Squared ν r s momentWeight
    (fun t => D k (rot i j (flowLog ν r s t))) := by
  have h₁ := sub_square (coord_square (hessian ν r j k hs) i)
    (coord_square (hessian ν r i k hs) j)
  have h₂ := square_scale (if k = i then 1 else 0 : ℝ) (score ν r j hs).enlarge
  have h₃ := square_scale (if k = j then 1 else 0 : ℝ) (score ν r i hs).enlarge
  refine (sub_square (add_square h₁ h₂) h₃).congr fun t _ hn x => ?_
  let _ := hn.prob
  dsimp only [flowLog]
  rw [D_rot i j k x (smooth_logMix (ν t) r hs)]
  rfl

end Envelope
end
end Landau.Velocity
