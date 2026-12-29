module
public import Sharp.Veil29Moments
public import Sharp.Veil29Algebra
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory
noncomputable section
set_option autoImplicit false

namespace Veil29

/-- The envelope from `scale_score_bracket_sq_le` has standard Gaussian
expectation `40/3` after multiplication by the squared coordinate. -/
theorem mean_gauss_scale_envelope (i : Fin 3) :
    Mean volume (40 / 3 : ℝ)
      (fun x : Space 3 => x i ^ 2 * envelope (x i ^ 2) *
        gauss (d := 3) 1 x) := by
  have h2raw := Landau.Velocity.mean_gauss_pair (d := 3) i i
    (by norm_num : (0:ℝ) < 1)
  have h2 : Mean volume 1
      (fun x : Space 3 => x i ^ 2 * gauss (d := 3) 1 x) := by
    have hval : (if i = i then (1:ℝ) else 0) = 1 := by simp
    have h := h2raw.change_value hval
    exact h.congr fun x => by ring
  have h4raw := ScoreMom28.mean_gauss_four (d := 3) i i i i
  have h4 : Mean volume 3
      (fun x : Space 3 => x i ^ 4 * gauss (d := 3) 1 x) := by
    have hval : (if i = i then (1:ℝ) else 0) * (if i = i then 1 else 0) +
        (if i = i then 1 else 0) * (if i = i then 1 else 0) +
        (if i = i then 1 else 0) * (if i = i then 1 else 0) = 3 := by simp; norm_num
    have h := h4raw.change_value hval
    exact h.congr fun x => by ring
  have h6 := mean_gauss_coord_six i
  have hpoly : ∀ x : Space 3,
      x i ^ 2 * envelope (x i ^ 2) =
        (11 / 9 : ℝ) * x i ^ 6 - (14 / 3 : ℝ) * x i ^ 4 + 9 * x i ^ 2 := by
    intro x
    unfold envelope
    ring
  have hfun : (fun x : Space 3 => x i ^ 2 * envelope (x i ^ 2) *
      gauss (d := 3) 1 x) =
      fun x => ((11 / 9 : ℝ) * x i ^ 6 - (14 / 3 : ℝ) * x i ^ 4 +
        9 * x i ^ 2) * gauss (d := 3) 1 x := by
    funext x
    rw [hpoly]
  have hi : Integrable (fun x : Space 3 =>
      ((11 / 9 : ℝ) * x i ^ 6 - (14 / 3 : ℝ) * x i ^ 4 +
        9 * x i ^ 2) * gauss (d := 3) 1 x) := by
    have h := ((h6.integrable.const_mul (11 / 9 : ℝ)).sub
      (h4.integrable.const_mul (14 / 3 : ℝ))).add (h2.integrable.const_mul 9)
    exact h.congr (ae_of_all _ fun x => by
      change (11 / 9 : ℝ) * (x i ^ 6 * gauss (d := 3) 1 x) -
        (14 / 3 : ℝ) * (x i ^ 4 * gauss (d := 3) 1 x) +
        9 * (x i ^ 2 * gauss (d := 3) 1 x) = _
      ring)
  have hval : (∫ x : Space 3,
      ((11 / 9 : ℝ) * x i ^ 6 - (14 / 3 : ℝ) * x i ^ 4 +
        9 * x i ^ 2) * gauss (d := 3) 1 x) = 40 / 3 := by
    calc
      _ = ∫ x : Space 3, (11 / 9 : ℝ) * (x i ^ 6 * gauss (d := 3) 1 x) -
          (14 / 3 : ℝ) * (x i ^ 4 * gauss (d := 3) 1 x) +
          9 * (x i ^ 2 * gauss (d := 3) 1 x) := by
            apply integral_congr_ae
            filter_upwards [] with x
            ring
      _ = (11 / 9 : ℝ) * (∫ x : Space 3, x i ^ 6 * gauss (d := 3) 1 x) -
          (14 / 3 : ℝ) * (∫ x : Space 3, x i ^ 4 * gauss (d := 3) 1 x) +
          9 * (∫ x : Space 3, x i ^ 2 * gauss (d := 3) 1 x) := by
            rw [integral_add]
            · rw [integral_sub]
              · rw [integral_const_mul, integral_const_mul, integral_const_mul,
                  h6.value, h4.value, h2.value]
              · exact h6.integrable.const_mul (11 / 9 : ℝ)
              · exact h4.integrable.const_mul (14 / 3 : ℝ)
            · exact ((h6.integrable.const_mul (11 / 9 : ℝ)).sub
                (h4.integrable.const_mul (14 / 3 : ℝ)))
            · exact h2.integrable.const_mul 9
      _ = 40 / 3 := by rw [h6.value, h4.value, h2.value]; norm_num
  have hi' : Integrable (fun x : Space 3 => x i ^ 2 * envelope (x i ^ 2) *
      gauss (d := 3) 1 x) :=
    hi.congr (ae_of_all _ fun x => (congrFun hfun x).symm)
  refine ⟨hi', ?_⟩
  calc
    (∫ x : Space 3, x i ^ 2 * envelope (x i ^ 2) * gauss (d := 3) 1 x) =
        ∫ x, ((11 / 9 : ℝ) * x i ^ 6 - (14 / 3 : ℝ) * x i ^ 4 +
          9 * x i ^ 2) * gauss (d := 3) 1 x := by rw [hfun]
    _ = 40 / 3 := hval

end Veil29
end
end Landau.Sharp
