module

public import NewBounds.Escape.Strict

@[expose] public section

namespace Landau.Velocity.Escape
open MeasureTheory
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {d : ℕ} {t : ℝ}

theorem noise_pos (ht : 0 < t) : 0 < escapeS t := by
  exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))

theorem diagonal_pos (hd : 2 ≤ d) (inst : NeZero d) (ht : 0 < t) (i : Fin d) :
    0 < diagonal (escapeOrigin d hd inst 0 t) i := by
  obtain ⟨hr,hl,hu⟩ := escape_ratio_bounds d hd ht
  have hs := noise_pos ht
  have he := (div_pos_iff_of_pos_right hs).mp (hr.trans hl)
  rw [escape_origin_diagonal d hd inst 0 i ht.le]
  split
  · exact sub_pos.mpr ((div_lt_one hs).mp hu)
  · exact add_pos hs (div_pos he (order_pos hd))

theorem weights (hd : 2 ≤ d) (inst : NeZero d) (ht : 0 < t) (n : ℕ) :
    diffusivity (escapeMixture d hd inst n t) =
      prescribed (escapeCloud d hd 0).start t := by
  have h := escape_flow d hd inst n
  rw [h.1.prescribed_eq ht.le, h.2, escapeCloud_prescribed_eq]

theorem axis_weight (hd : 2 ≤ d) (i : Fin d) :
    prescribed (escapeCloud d hd 0).start t i =
      if i.val = 0 then 1 - escapeR d t else 1 + escapeR d t / order d := by
  rw [prescribed, diffusivity, escapeCloud_diagonal]
  change 1 + escapeR d t * (((d:ℝ) - _) / order d - 1) = _
  split
  · simp [sub_eq_add_neg]
  · have hq := order_pos hd
    have he : (d:ℝ) = order d + 1 := by unfold order; ring
    field_simp
    linarith [congrArg (fun a => escapeR d t * a) he]

private theorem axis_sum (hd : 2 ≤ d) (a b : ℝ) :
    (∑ i : Fin d, if i.val = 0 then a else b) = a + order d * b := by
  let j : Fin d := ⟨0, by omega⟩
  have he (i : Fin d) : (if i.val = 0 then a else b) =
      (if i = j then a-b else 0) + b := by
    have hi : i.val = 0 ↔ i = j := ⟨fun h => Fin.ext h, by rintro rfl; rfl⟩
    simp only [hi]
    split <;> ring
  simp_rw [he]
  rw [Finset.sum_add_distrib]
  simp [order]
  ring

theorem axis_value (hd : 2 ≤ d) (inst : NeZero d) (ht : 0 < t) :
    (∑ i, prescribed (escapeCloud d hd 0).start t i /
      diagonal (escapeOrigin d hd inst 0 t) i) =
    (1-escapeR d t)/(escapeS t-escapeEll d t) +
    order d*(1+escapeR d t/order d)/(escapeS t+escapeEll d t/order d) := by
  rw [mul_div_assoc, ← axis_sum hd]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [axis_weight, escape_origin_diagonal d hd inst 0 i ht.le]
  split <;> rfl

/-- The excess above the sharp radial value, certified by one coordinate
Cramér bound along the escaping-energy family. -/
def margin (d : ℕ) (t : ℝ) : ℝ :=
  let x := escapeEll d t / escapeS t
  (d:ℝ)*x*(x-escapeR d t)/(Real.exp (-2*t)*(1-x)*(order d+x))

theorem margin_pos (hd : 2 ≤ d) (ht : 0 < t) : 0 < margin d t := by
  obtain ⟨hr,hl,hu⟩ := escape_ratio_bounds d hd ht
  have hx := hr.trans hl
  have hq := order_pos hd
  have hdp : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  unfold margin
  dsimp only
  positivity

private theorem margin_identity {q r s x u : ℝ} (hq : 0 < q) (hs : 0 < s)
    (hu : 0 < u) (hx : 0 < x) (hx1 : x < 1) (hsu : s = 1-u) :
    (q+1) + (q+1)*x*(x-r)/(u*(1-x)*(q+x)) =
    (u⁻¹-1)*((1-r)/(s-s*x)+q*(1+r/q)/(s+s*x/q)-(q+1)) := by
  have h1 := sub_pos.mpr hx1
  have h2 := add_pos hq hx
  rw [show s-s*x = s*(1-x) by ring, show s+s*x/q = s*(q+x)/q by
    field_simp]
  have h3 : u⁻¹-1 = s/u := by rw [hsu]; field_simp
  rw [h3]
  field_simp
  rw [hsu]
  ring

theorem scale_value (hd : 2 ≤ d) (ht : 0 < t) :
    (d:ℝ) + margin d t = (Real.exp (2*t)-1) *
      ((1-escapeR d t)/(escapeS t-escapeEll d t) +
        order d*(1+escapeR d t/order d)/(escapeS t+escapeEll d t/order d) - d) := by
  obtain ⟨hr,hl,hu⟩ := escape_ratio_bounds d hd ht
  have hs := noise_pos ht
  have h := margin_identity (r := escapeR d t) (order_pos hd) hs
    (Real.exp_pos (-2*t)) (hr.trans hl) hu rfl
  have he : order d + 1 = (d:ℝ) := by unfold order; ring
  rw [he, ← Real.exp_neg, show -(-2*t) = 2*t by ring, mul_div_cancel₀ _ hs.ne'] at h
  exact h

end
end Landau.Velocity.Escape
