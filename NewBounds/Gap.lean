module

public import NewBounds.Differential

@[expose] public section


namespace Landau.Velocity.Gap
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

variable {d : ℕ} {μ : Measure (Space d)} {ν ξ : Curve d} {t : ℝ}

open Landau.Dynamics Landau.High Landau.Velocity.Improved
variable {a b r s : ℝ} {U : Path d} {M : ℝ → Fin d → ℝ}


-- The next two helpers are private in Landau.DynamicsCore.
-- Restate their proofs here to leave the original library unchanged.
private theorem ratio_lipschitzOn_nonneg {C : ℝ} (hC : 0 < C) :
    LipschitzOnWith (Real.toNNReal (1 / C)) (ratio C) (Ici 0) := by
  apply LipschitzOnWith.of_dist_le'
  intro x hx y hy
  have hx0 : 0 ≤ x := hx
  have hy0 : 0 ≤ y := hy
  have hdx : 0 < C + x := by linarith
  have hdy : 0 < C + y := by linarith
  have hden : 0 < (C + x) * (C + y) := mul_pos hdx hdy
  have hden_lower : C ^ 2 ≤ (C + x) * (C + y) := by nlinarith
  have hcoef : C / ((C + x) * (C + y)) ≤ 1 / C := by
    rw [div_le_iff₀ hden]
    field_simp
    nlinarith
  have hdiff : ratio C x - ratio C y = C * (x - y) / ((C + x) * (C + y)) := by
    simp only [ratio]
    field_simp
    ring
  rw [Real.dist_eq, Real.dist_eq, hdiff, abs_div, abs_mul, abs_of_pos hC,
    abs_of_pos hden]
  calc
    C * |x - y| / ((C + x) * (C + y)) =
        (C / ((C + x) * (C + y))) * |x - y| := by ring
    _ ≤ (1 / C) * |x - y| := mul_le_mul_of_nonneg_right hcoef (abs_nonneg _)
    _ = (1 / C) * dist x y := by rw [Real.dist_eq]

private theorem ratio_exponential_comparison {a b : ℝ} (hab : a ≤ b)
    (q : ℝ → ℝ)
    (hq : AbsolutelyContinuousOnInterval q a b)
    (hqode : ∀ᵐ x, x ∈ uIcc a b → deriv q x + 2 * q x ≤ 0) :
    q b ≤ Real.exp (-2 * (b - a)) * q a := by
  let r : ℝ → ℝ := fun t => Real.exp (2 * t) * q t
  have hexp : ContDiffOn ℝ 1 (fun t : ℝ => Real.exp (2 * t)) (uIcc a b) := by
    exact (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).contDiffOn
  have hr : AbsolutelyContinuousOnInterval r a b :=
    (hexp.absolutelyContinuousOnInterval).mul hq
  have hrderiv : ∀ᵐ x, x ∈ uIcc a b → deriv r x ≤ 0 := by
    filter_upwards [hq.ae_differentiableAt, hqode] with x hdiff hode hx
    have hq' : HasDerivAt q (deriv q x) x := hdiff hx |>.hasDerivAt
    have hinner : HasDerivAt (fun t : ℝ => 2 * t) 2 x := by
      convert (hasDerivAt_const x 2).mul (hasDerivAt_id x) using 1
      · funext t
        simp [mul_comm]
      · simp
    have hexp' : HasDerivAt (fun t : ℝ => Real.exp (2 * t))
        (2 * Real.exp (2 * x)) x := by
      simpa [Function.comp_def, mul_comm] using
        (Real.hasDerivAt_exp (2 * x)).comp x hinner
    have hprod := hexp'.mul hq'
    have hformula : deriv r x =
        Real.exp (2 * x) * (deriv q x + 2 * q x) := by
      have h := hprod.deriv
      change deriv (fun t : ℝ => Real.exp (2 * t) * q t) x = _ at h
      dsimp [r]
      rw [h]
      ring
    rw [hformula]
    exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt (Real.exp_pos _)) (hode hx)
  have hnegint : 0 ≤ ∫ x in a..b, -deriv r x := by
    apply intervalIntegral.integral_nonneg_of_ae_restrict hab
    apply (ae_restrict_iff' measurableSet_Icc).2
    filter_upwards [hrderiv] with x hx hxI
    exact neg_nonneg.mpr (hx (by simpa [uIcc_of_le hab] using hxI))
  have hFTC := hr.integral_deriv_eq_sub
  have hsub : r b - r a ≤ 0 := by
    rw [intervalIntegral.integral_neg, hFTC] at hnegint
    linarith
  have hprodle : Real.exp (2 * b) * q b ≤ Real.exp (2 * a) * q a := by
    dsimp [r] at hsub
    linarith
  have hexprel : Real.exp (2 * a) =
      Real.exp (-2 * (b - a)) * Real.exp (2 * b) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hpos : 0 < Real.exp (2 * b) := Real.exp_pos _
  have hmul : Real.exp (2 * b) * q b ≤
      Real.exp (2 * b) * (Real.exp (-2 * (b - a)) * q a) := by
    calc
      Real.exp (2 * b) * q b ≤ Real.exp (2 * a) * q a := hprodle
      _ = Real.exp (2 * b) * (Real.exp (-2 * (b - a)) * q a) := by
        calc
          _ = (Real.exp (-2 * (b - a)) * Real.exp (2 * b)) * q a := by
            rw [hexprel]
          _ = _ := by ring
  exact le_of_mul_le_mul_left hmul hpos

variable {C : ℝ}

/-- The compactifying transform has the value one at infinite cost. -/
def fraction (C : ℝ) (D : ℝ≥0∞) : ℝ :=
  if D = ⊤ then 1 else ratio C D.toReal

theorem ratio_le (hC : 0 < C) {x : ℝ} (hx : 0 ≤ x) : ratio C x ≤ 1 :=
  (div_le_iff₀ (by positivity : 0 < C+x)).mpr (by linarith)

theorem bounded (hC : 0 < C) {x y t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 ≤ t)
    (h : y ≤ decayProfile C t x) :
    ratio C y ≤ Real.exp (-2*t)*ratio C x := by
  have he := Real.exp_le_one_iff.mpr (show -2*t ≤ 0 by linarith)
  rw [decayProfile] at h
  have hp : 0 < 1+(1-Real.exp (-2*t))*x/C :=
    add_pos_of_pos_of_nonneg one_pos (div_nonneg
      (mul_nonneg (sub_nonneg.mpr he) hx) hC.le)
  rw [le_div_iff₀ hp] at h
  unfold ratio
  field_simp
  have hmul := mul_le_mul_of_nonneg_left h hC.le
  field_simp at hmul
  linarith only [hmul]

/-- A constant lower bound on the anisotropic forcing over an interval.
The initial subinterval allows a uniform margin even at infinite initial cost. -/
theorem scalar {c L G : ℝ} {y : ℝ → ℝ} (hC : 0 < C) (hcb : c ≤ b)
    (hac : AbsolutelyContinuousOnInterval y c b)
    (hn : ∀ x ∈ Icc c b, 0 ≤ y x)
    (hl : L ≤ 1) (hg : 0 ≤ G)
    (hu : ∀ x ∈ Icc c b, ratio C (y x) ≤ L)
    (ho : ∀ᵐ x ∂volume.restrict (Icc c b),
      deriv y x+2*y x+2*(y x)^2/C+G ≤ 0) :
    ratio C (y b) + (1-Real.exp (-2*(b-c)))*G*(1-L)^2/(2*C) ≤
      Real.exp (-2*(b-c))*ratio C (y c) := by
  let F := G*(1-L)^2/(2*C)
  let w := fun x => ratio C (y x)
  have hw : AbsolutelyContinuousOnInterval w c b := by
    apply (ratio_lipschitzOn_nonneg hC).comp_absolutelyContinuousOnInterval _ hac
    intro x hx
    exact hn x (by simpa only [uIcc_of_le hcb] using hx)
  have ha : AbsolutelyContinuousOnInterval (fun t => w t+F) c b :=
    hw.add (by exact (contDiff_const.contDiffOn).absolutelyContinuousOnInterval)
  rw [ae_restrict_iff' measurableSet_Icc] at ho
  have hode : ∀ᵐ x, x ∈ uIcc c b → deriv (fun t => w t+F) x + 2*(w x+F) ≤ 0 := by
    filter_upwards [hac.ae_differentiableAt,ho] with x hd hstat hx
    have hi : x ∈ Icc c b := by simpa only [uIcc_of_le hcb] using hx
    have hx0 := hn x hi
    have hpos : 0 < C + y x := by linarith
    have hy := (hd hx).hasDerivAt
    have hden : HasDerivAt (fun t => C + y t) (deriv y x) x := by
      convert (hasDerivAt_const x C).add hy using 1
      simp
    have hdw : HasDerivAt w (C * deriv y x / (C + y x)^2) x := by
      have hh := hy.div hden hpos.ne'
      change HasDerivAt (fun t => y t / (C+y t)) _ x at hh
      rw [show C*deriv y x/(C+y x)^2 =
        (deriv y x*(C+y x)-y x*deriv y x)/(C+y x)^2 by ring]
      exact hh
    rw [(hdw.add_const F).deriv]
    have hs := pow_le_pow_left₀ (sub_nonneg.mpr hl)
      (sub_le_sub_left (hu x hi) 1) 2
    have hs' := mul_le_mul_of_nonneg_left hs (div_nonneg hg hC.le)
    have ht : C * deriv y x / (C+y x)^2 + 2*w x +
        G/C*(1-ratio C (y x))^2 ≤ 0 := by
      have hmul := mul_nonpos_of_nonneg_of_nonpos hC.le (hstat hi)
      dsimp [w,ratio]
      field_simp
      field_simp at hmul
      linarith only [mul_nonpos_of_nonneg_of_nonpos hC.le hmul]
    have he : 2*F = G/C*(1-L)^2 := by dsimp [F]; ring
    linarith only [ht,he,hs']
  have h := ratio_exponential_comparison hcb _ ha hode
  change w b + F ≤ _ * (w c + F) at h
  dsimp only [w,F] at h
  simp only [div_eq_mul_inv] at h ⊢
  linarith only [h]

end
end Landau.Velocity.Gap
