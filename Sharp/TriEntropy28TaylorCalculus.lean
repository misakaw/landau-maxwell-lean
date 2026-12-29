module
public import Sharp.TriEntropy28Taylor
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
@[expose] public section
namespace Landau.Sharp
open Set Filter Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace TriEntropy
open TriMoment.Angular (Remainder)

/-- A bounded derivative gives a global Lipschitz estimate, proved with the
real mean value theorem. -/
theorem abs_sub_le_of_hasDerivAt_bound {g g' : ℝ → ℝ} {M : ℝ}
    (hg : ∀ x, HasDerivAt g (g' x) x)
    (hbound : ∀ x, |g' x| ≤ M) (x y : ℝ) :
    |g x-g y| ≤ M*|x-y| := by
  by_cases hxy : x = y
  · subst y
    simp
  · rcases lt_or_gt_of_ne hxy with hlt | hgt
    · obtain ⟨c,hc,hcval⟩ := exists_hasDerivAt_eq_slope g g'
        hlt (fun z hz => (hg z).continuousAt.continuousWithinAt)
        (fun z hz => hg z)
      have hcM := hbound c
      rw [abs_sub_comm, abs_of_neg (sub_neg.mpr hlt)]
      have hdiv : abs ((g y-g x)/(y-x)) = abs (g y-g x)/(y-x) := by
        rw [abs_div, abs_of_pos (sub_pos.mpr hlt)]
      rw [hcval, hdiv] at hcM
      have hm := (div_le_iff₀ (sub_pos.mpr hlt)).mp hcM
      nlinarith [hm]
    · obtain ⟨c,hc,hcval⟩ := exists_hasDerivAt_eq_slope g g'
        hgt (fun z hz => (hg z).continuousAt.continuousWithinAt)
        (fun z hz => hg z)
      have hcM := hbound c
      rw [abs_of_pos (sub_pos.mpr hgt)]
      have hdiv : abs ((g x-g y)/(x-y)) = abs (g x-g y)/(x-y) := by
        rw [abs_div, abs_of_pos (sub_pos.mpr hgt)]
      rw [hcval, hdiv] at hcM
      have hm := (div_le_iff₀ (sub_pos.mpr hgt)).mp hcM
      nlinarith [hm]

/-- If `f' = g` and `g'` is bounded by M, the first-order remainder is at
most M times the squared interval length. -/
theorem remainder_of_hasDerivAt_bound {f g g' : ℝ → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hf : ∀ x, HasDerivAt f (g x) x)
    (hg : ∀ x, HasDerivAt g (g' x) x)
    (hbound : ∀ x, |g' x| ≤ M) : Remainder M f g := by
  intro u v
  by_cases huv : u = v
  · subst v
    simp
  · rcases lt_or_gt_of_ne huv with huv | hvu
    · obtain ⟨c,hc,hcval⟩ := exists_hasDerivAt_eq_slope f g huv
        (fun x hx => (hf x).continuousAt.continuousWithinAt)
        (fun x hx => hf x)
      have hgc := abs_sub_le_of_hasDerivAt_bound hg hbound c v
      have hlen : |c-v| ≤ |u-v| := by
        rw [abs_of_nonpos (sub_nonpos.mpr (le_of_lt hc.2))]
        rw [abs_of_neg (sub_neg.mpr huv)]
        linarith [hc.1, hc.2]
      have hline : f u-f v = (u-v)*g c := by
        rw [hcval]
        field_simp [ne_of_gt (sub_pos.mpr huv)]; ring
      have hdiff : abs (f u-f v-(u-v)*g v) = abs (u-v)*abs (g c-g v) := by
        rw [show f u-f v-(u-v)*g v = (u-v)*(g c-g v) by rw [hline]; ring, abs_mul]
      rw [hdiff]
      calc
        abs (u-v)*abs (g c-g v) ≤ abs (u-v)*(M*abs (c-v)) :=
          mul_le_mul_of_nonneg_left hgc (abs_nonneg _)
        _ ≤ abs (u-v)*(M*abs (u-v)) := by
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlen hM)
            (abs_nonneg _)
        _ = M*(u-v)^2 := by calc
          _ = M*(abs (u-v))^2 := by ring
          _ = _ := by rw [sq_abs]
    · obtain ⟨c,hc,hcval⟩ := exists_hasDerivAt_eq_slope f g hvu
        (fun x hx => (hf x).continuousAt.continuousWithinAt)
        (fun x hx => hf x)
      have hgc := abs_sub_le_of_hasDerivAt_bound hg hbound c v
      have hlen : |c-v| ≤ |u-v| := by
        rw [abs_of_nonneg (sub_nonneg.mpr (le_of_lt hc.1))]
        rw [abs_of_pos (sub_pos.mpr (by linarith [hvu]))]
        linarith [hc.2]
      have hline : f u-f v = (u-v)*g c := by
        rw [hcval]
        field_simp [ne_of_gt (sub_pos.mpr hvu)]
      have hdiff : abs (f u-f v-(u-v)*g v) = abs (u-v)*abs (g c-g v) := by
        rw [show f u-f v-(u-v)*g v = (u-v)*(g c-g v) by rw [hline]; ring, abs_mul]
      rw [hdiff]
      calc
        abs (u-v)*abs (g c-g v) ≤ abs (u-v)*(M*abs (c-v)) :=
          mul_le_mul_of_nonneg_left hgc (abs_nonneg _)
        _ ≤ abs (u-v)*(M*abs (u-v)) := by
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlen hM)
            (abs_nonneg _)
        _ = M*(u-v)^2 := by calc
          _ = M*(abs (u-v))^2 := by ring
          _ = _ := by rw [sq_abs]

end TriEntropy
end
end Landau.Sharp
