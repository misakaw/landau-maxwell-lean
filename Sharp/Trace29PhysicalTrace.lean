module
public import Sharp.Trace29Trace

@[expose] public section
namespace Landau.Sharp.Trace29

open scoped BigOperators

def physicalStepVariance {d : ℕ} (k : Fin d) (w l δ j θ : ℝ)
    (a : Fin d → ℝ) : Fin d → ℝ := fun b =>
  if b = k then w - (1 - δ) * l
  else w + j * (1 - δ) * l + θ * l * a b

theorem physical_step_trace {d : ℕ} (k : Fin d)
    (w l δ j θ : ℝ) (a : Fin d → ℝ)
    (hj : j * ((d : ℝ) - 1) = 1)
    (hak : a k = 0) (hasum : ∑ b, a b = 0) :
    ∑ b, physicalStepVariance k w l δ j θ a b = (d : ℝ) * w := by
  let cold : Fin d → ℝ := fun b => w + j * (1 - δ) * l + θ * l * a b
  let hot : ℝ := w - (1 - δ) * l
  have hsplit : (∑ b, if b = k then hot else cold b) =
      (∑ b, cold b) + (hot - cold k) := by
    have hpoint : (fun b : Fin d => if b = k then hot else cold b) =
        fun b => cold b + if b = k then hot - cold b else 0 := by
      funext b
      by_cases hb : b = k <;> simp [hb]
    rw [hpoint, Finset.sum_add_distrib]
    simp
  have hcold : (∑ b : Fin d, cold b) =
      (d : ℝ) * w + (d : ℝ) * (j * (1 - δ) * l) := by
    dsimp [cold]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hw : (∑ _b : Fin d, w) = (d : ℝ) * w := by simp
    have hc : (∑ _b : Fin d, j * (1 - δ) * l) =
        (d : ℝ) * (j * (1 - δ) * l) := by simp
    have ha' : (∑ b : Fin d, θ * l * a b) = θ * l * ∑ b, a b := by
      rw [Finset.mul_sum]
    rw [hw, hc, ha', hasum]
    ring
  have hk : cold k = w + j * (1 - δ) * l := by simp [cold, hak]
  change (∑ b : Fin d, if b = k then hot else cold b) = (d : ℝ) * w
  rw [hsplit, hcold, hk]
  have hcoef : (d : ℝ) * j - 1 - j = 0 := by nlinarith [hj]
  have hcanc : (d : ℝ) * (j * (1 - δ) * l) - (1 - δ) * l -
      j * (1 - δ) * l = 0 := by
    calc
      _ = ((d : ℝ) * j - 1 - j) * ((1 - δ) * l) := by ring
      _ = 0 := by rw [hcoef]; ring
  nlinarith [hcanc]

end Landau.Sharp.Trace29
end
