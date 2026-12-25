module

public import Sharp.Noise
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

namespace Landau.Sharp

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- The scalar projection bound used in the paper. -/
def projectionBound (R J c l : ℝ) : ℝ :=
  if R ≥ 2 * l * c then
    (c - l * J + Real.sqrt (J * (R - 2 * l * c + l ^ 2 * J))) / 2
  else R / (4 * l)

private theorem le_sqrt_of_sq_le {x y : ℝ} (_hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : x ^ 2 ≤ y) : x ≤ Real.sqrt y := by
  by_contra hn
  have hs : Real.sqrt y < x := lt_of_not_ge hn
  have hprod : 0 < (x - Real.sqrt y) * (x + Real.sqrt y) :=
    mul_pos (sub_pos.mpr hs) (add_pos_of_pos_of_nonneg (lt_of_le_of_lt (Real.sqrt_nonneg _) hs) (Real.sqrt_nonneg _))
  have hsq : Real.sqrt y ^ 2 < x ^ 2 := by nlinarith
  rw [Real.sq_sqrt hy] at hsq
  linarith

private theorem sqrt_product_le_add {A l x e : ℝ}
    (hA : 0 ≤ A) (hl : 0 ≤ l) (hx : 0 ≤ x) (he : 0 ≤ e) :
    x * Real.sqrt (A + 2 * l * e + l ^ 2 * x ^ 2) ≤
      e + x * Real.sqrt (A + l ^ 2 * x ^ 2) := by
  have hB : 0 ≤ A + l ^ 2 * x ^ 2 := by positivity
  have hsB : 0 ≤ Real.sqrt (A + l ^ 2 * x ^ 2) := Real.sqrt_nonneg _
  have hsqB : (Real.sqrt (A + l ^ 2 * x ^ 2)) ^ 2 = A + l ^ 2 * x ^ 2 :=
    Real.sq_sqrt hB
  have hrootBL : l * x ≤ Real.sqrt (A + l ^ 2 * x ^ 2) := by
    apply le_sqrt_of_sq_le (mul_nonneg hl hx) hB
    nlinarith [sq_nonneg (l * x)]
  have hleft : 0 ≤ x * Real.sqrt (A + 2 * l * e + l ^ 2 * x ^ 2) := by positivity
  have hright : 0 ≤ e + x * Real.sqrt (A + l ^ 2 * x ^ 2) := by positivity
  apply (sq_le_sq₀ hleft hright).mp
  have hsqA : (Real.sqrt (A + 2 * l * e + l ^ 2 * x ^ 2)) ^ 2 =
      A + 2 * l * e + l ^ 2 * x ^ 2 := Real.sq_sqrt (by positivity)
  have haux : 0 ≤ e * x * (Real.sqrt (A + l ^ 2 * x ^ 2) - l * x) :=
    mul_nonneg (mul_nonneg he hx) (sub_nonneg.mpr hrootBL)
  nlinarith [hsqA, hsqB, haux]

private theorem sqrt_quad_monotone {A l x X : ℝ}
    (hA : 0 ≤ A) (hl : 0 ≤ l) (hx : 0 ≤ x) (hX : x ≤ X) :
    -l * x ^ 2 + x * Real.sqrt (A + l ^ 2 * x ^ 2) ≤
      -l * X ^ 2 + X * Real.sqrt (A + l ^ 2 * X ^ 2) := by
  have hX0 : 0 ≤ X := le_trans hx hX
  let t : ℝ := x ^ 2
  let T : ℝ := X ^ 2
  have htT : t ≤ T := by dsimp [t, T]; nlinarith
  have ht0 : 0 ≤ t := by dsimp [t]; positivity
  have hT0 : 0 ≤ T := by dsimp [T]; positivity
  have hΔ : 0 ≤ T - t := sub_nonneg.mpr htT
  have hBt : 0 ≤ t * (A + l ^ 2 * t) := by positivity
  have hBT : 0 ≤ T * (A + l ^ 2 * T) := by positivity
  have hfactor : 0 ≤ A + 2*l^2*t - 2*l*Real.sqrt (t*(A+l^2*t)) := by
    have hleft : 0 ≤ 2*l*Real.sqrt (t*(A+l^2*t)) := by positivity
    have hright : 0 ≤ A+2*l^2*t := by positivity
    have hs : (2*l*Real.sqrt (t*(A+l^2*t)))^2 ≤ (A+2*l^2*t)^2 := by
      have hst := Real.sq_sqrt hBt
      nlinarith [sq_nonneg A]
    have hcmp := (sq_le_sq₀ hleft hright).mp hs
    linarith
  have hgap : Real.sqrt (t*(A+l^2*t)) + l*(T-t) ≤ Real.sqrt (T*(A+l^2*T)) := by
    apply le_sqrt_of_sq_le (by positivity) hBT
    have hst := Real.sq_sqrt hBt
    have hsT := Real.sq_sqrt hBT
    have hfactorΔ := mul_nonneg hΔ hfactor
    nlinarith [hst, hsT]
  have hxroot : Real.sqrt (t*(A+l^2*t)) = x*Real.sqrt (A+l^2*x^2) := by
    dsimp [t]
    rw [show x ^ 2 * (A+l^2*x^2) = x^2*(A+l^2*x^2) by rfl,
      Real.sqrt_mul (sq_nonneg x), Real.sqrt_sq_eq_abs, abs_of_nonneg hx]
  have hXroot : Real.sqrt (T*(A+l^2*T)) = X*Real.sqrt (A+l^2*X^2) := by
    dsimp [T]
    rw [Real.sqrt_mul (sq_nonneg X), Real.sqrt_sq_eq_abs, abs_of_nonneg hX0]
  have hgap' : x * Real.sqrt (A+l^2*x^2) + l*(X^2-x^2) ≤ X*Real.sqrt (A+l^2*X^2) := by
    rw [hxroot, hXroot] at hgap
    exact hgap
  nlinarith [hgap']
/-- General Hilbert-space projection inequality.  The hypotheses are exactly
the norm and inner-product bounds used in the projection step. -/
theorem projection_bound
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {v t u : E} {R J c l : ℝ}
    (hR : 0 ≤ R) (hJ : 0 ≤ J) (hl : 0 ≤ l)
    (hT : ‖t‖ ^ 2 ≤ J) (hU : ‖u‖ ^ 2 ≤ R)
    (hc : @inner ℝ E _ t u ≤ c)
    (hv : ‖(2:ℝ) • v - t‖ = ‖t‖) :
    @inner ℝ E _ v u - l * ‖v‖ ^ 2 ≤ projectionBound R J c l := by
  let j : ℝ := ‖t‖ ^ 2
  let d0 : ℝ := @inner ℝ E _ t u
  let w : E := (2:ℝ) • v - t
  have ht0 : 0 ≤ ‖t‖ := norm_nonneg _
  have hj0 : 0 ≤ j := by dsimp [j]; positivity
  have hJj : j ≤ J := by exact hT
  have hdle : d0 ≤ c := hc
  have hU0 : 0 ≤ ‖u‖ := norm_nonneg _
  have hw : ‖w‖ = ‖t‖ := hv
  have hcore : @inner ℝ E _ v u - l * ‖v‖ ^ 2 ≤
      (d0 - l * j + Real.sqrt (j * (R - 2 * l * d0 + l ^ 2 * j))) / 2 := by
    have hdist : ‖u - l • t‖ ^ 2 ≤ R - 2 * l * d0 + l ^ 2 * j := by
      have hnorm := hU
      have hinnerNorm : ‖u - l • t‖ ^ 2 =
          ‖u‖ ^ 2 - 2 * l * d0 + l ^ 2 * j := by
        rw [norm_sub_sq_real, real_inner_smul_right, norm_smul,
          Real.norm_of_nonneg hl]
        have hcomm : @inner ℝ E _ u t = @inner ℝ E _ t u := real_inner_comm _ _
        rw [hcomm]
        dsimp [j, d0]
        ring
      rw [hinnerNorm]
      linarith
    have hradnon : 0 ≤ R - 2 * l * d0 + l ^ 2 * j := by
      nlinarith [hdist]
    have hcross : @inner ℝ E _ w (u - l • t) ≤ ‖w‖ * ‖u - l • t‖ :=
      real_inner_le_norm _ _
    have hprod : ‖w‖ * ‖u - l • t‖ ≤
        Real.sqrt (j * (R - 2 * l * d0 + l ^ 2 * j)) := by
      have hnormt : ‖t‖ = Real.sqrt j := by
        dsimp [j]
        rw [Real.sqrt_sq_eq_abs, abs_of_nonneg ht0]
      rw [hw, hnormt]
      have : ‖u - l • t‖ ≤ Real.sqrt (R - 2 * l * d0 + l ^ 2 * j) :=
        le_sqrt_of_sq_le (norm_nonneg _) hradnon hdist
      calc
        Real.sqrt j * ‖u - l • t‖ ≤ Real.sqrt j * Real.sqrt (R - 2*l*d0+l^2*j) :=
          mul_le_mul_of_nonneg_left this (Real.sqrt_nonneg _)
        _ = Real.sqrt (j * (R - 2*l*d0+l^2*j)) := by rw [Real.sqrt_mul hj0]
    have hiden : @inner ℝ E _ v u - l * ‖v‖ ^ 2 =
        (d0 - l * j + @inner ℝ E _ w (u - l • t)) / 2 := by
      have hvt : @inner ℝ E _ v t = ‖v‖ ^ 2 := by
        have hsq : ‖(2:ℝ) • v - t‖ ^ 2 = ‖t‖ ^ 2 := congrArg (fun z : ℝ => z ^ 2) hv
        rw [norm_sub_sq_real, real_inner_smul_left, norm_smul,
          Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at hsq
        nlinarith
      have hwdef : w = (2:ℝ) • v - t := rfl
      rw [hwdef]
      simp only [inner_sub_left, inner_sub_right, real_inner_smul_left,
        real_inner_smul_right]
      rw [show d0 = @inner ℝ E _ t u by rfl, show j = ‖t‖ ^ 2 by rfl]
      have htt : @inner ℝ E _ t t = ‖t‖ ^ 2 := real_inner_self_eq_norm_sq t
      rw [hvt, htt]
      ring
    rw [hiden]
    nlinarith [hcross, hprod]
  by_cases hbranch : R ≥ 2 * l * c
  · rw [projectionBound, ite_eq_left hbranch]
    have hA : 0 ≤ R - 2 * l * c := by linarith
    have hdif : 0 ≤ c - d0 := sub_nonneg.mpr hdle
    have hx : 0 ≤ Real.sqrt j := Real.sqrt_nonneg _
    have hX : Real.sqrt j ≤ Real.sqrt J := Real.sqrt_le_sqrt hJj
    have hrad : R - 2 * l * d0 + l ^ 2 * j =
        (R - 2 * l * c) + 2 * l * (c - d0) + l ^ 2 * (Real.sqrt j) ^ 2 := by
      rw [Real.sq_sqrt hj0]
      ring
    have hscale :
        d0 - l * j + Real.sqrt (j * (R - 2 * l * d0 + l ^ 2 * j)) ≤
        c - l * J + Real.sqrt (J * (R - 2 * l * c + l ^ 2 * J)) := by
      have hfirst := sqrt_product_le_add hA hl hx hdif
      have hsecond := sqrt_quad_monotone hA hl hx hX
      have hsqrtj : Real.sqrt (j * (R - 2*l*d0+l^2*j)) =
          Real.sqrt j * Real.sqrt ((R-2*l*c) + 2*l*(c-d0) + l^2*(Real.sqrt j)^2) := by
        rw [hrad, Real.sqrt_mul hj0]
      have hsqrtJ : Real.sqrt (J * (R-2*l*c+l^2*J)) =
          Real.sqrt J * Real.sqrt ((R-2*l*c)+l^2*(Real.sqrt J)^2) := by
        rw [Real.sq_sqrt hJ, Real.sqrt_mul hJ]
      rw [hsqrtj, hsqrtJ]
      simp only [Real.sq_sqrt hj0, Real.sq_sqrt hJ] at hfirst hsecond ⊢
      linarith only [hfirst,hsecond]
    linarith [hcore, hscale]
  · have hstrict : R < 2 * l * c := lt_of_not_ge hbranch
    have hlpos : 0 < l := by
      by_contra hnot
      have hlzero : l = 0 := le_antisymm (not_lt.mp hnot) hl
      subst l
      linarith [hR]
    rw [projectionBound, ite_eq_right (not_le.mpr hstrict)]
    exact projection_fallback v u hlpos hU

#print axioms projection_bound
end
end Landau.Sharp
