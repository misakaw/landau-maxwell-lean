module
public import Sharp.Covariance
public import Sharp.Continuation
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section
namespace Landau.Sharp
open Set Filter Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

/-- The same chord source as `lateBracket`, with covariance bounds extended
from `u ≤ 3/16` to `u ≤ 1/5`. -/
def fastLateSlope (β : ℝ) := (1/(1+2*β) - 13/32)/(1+β/5)

def fastLateBracket (β u : ℝ) :=
  (3+β/2)*(1-u*fastLateSlope β)-5*(1-u)/(2*(1+u+2*β*u))

def fastLatePolynomial (β : ℝ) :=
  22+803*β+4909*β^2+6543*β^3+1141*β^4-314*β^5-64*β^6

private theorem exp_thirteen_eighths_gt_five :
    5 < Real.exp (13/8 : ℝ) := by
  have hstep : (133/128 : ℝ) ≤ Real.exp (5/128) := by
    have h := Real.add_one_le_exp (5/128 : ℝ)
    linarith
  have hpow : (133/128 : ℝ)^16 ≤ Real.exp (5/8 : ℝ) := by
    have hp := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 133/128) hstep 16
    have he : Real.exp (5/8 : ℝ) = Real.exp (5/128 : ℝ)^16 := by
      rw [show (5/8 : ℝ) = (16:ℕ)*(5/128) by norm_num, Real.exp_natCast_mul]
    rw [he]
    exact hp
  have hnum : (5:ℝ) < (2.7182818283:ℝ)*(133/128)^16 := by norm_num
  have hmul := mul_lt_mul_of_pos_right Real.exp_one_gt_d9 (by positivity : 0 < (133/128:ℝ)^16)
  have hmul' : (2.7182818283:ℝ)*(133/128)^16 <
      Real.exp 1 * Real.exp (5/8 : ℝ) := by
    exact hmul.trans_le (mul_le_mul_of_nonneg_left hpow (Real.exp_pos 1).le)
  have he : Real.exp 1 * Real.exp (5/8 : ℝ) = Real.exp (13/8 : ℝ) := by
    rw [← Real.exp_add]
    congr 1
    norm_num
  linarith

private theorem exp_three_halves_lt_five : Real.exp (3/2 : ℝ) < 5 := by
  have h1 : Real.exp 1 < 11/4 := by
    exact lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by
    rw [show (3:ℝ) = (3:ℕ)*1 by norm_num, Real.exp_natCast_mul]
  have hp : Real.exp 1 ^ 3 < (11/4:ℝ)^3 :=
    pow_lt_pow_left₀ h1 (Real.exp_pos _).le (by norm_num)
  have hs : Real.exp (3/2:ℝ)^2 = Real.exp 3 := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    norm_num
  have hsquare : Real.exp (3/2:ℝ)^2 < 25 := by
    rw [hs,h3]
    nlinarith [hp]
  have hpos : 0 < Real.exp (3/2:ℝ) := Real.exp_pos _
  nlinarith

theorem fastLate_time {t u : ℝ} (hU : u = Real.exp (-2*t)) (hu : u ≤ 1/5) :
    3/4 < t := by
  have hE : 5 ≤ Real.exp (2*t) := by
    have h := hU ▸ hu
    rw [neg_mul, Real.exp_neg, inv_eq_one_div,
      div_le_div_iff₀ (Real.exp_pos _) (by norm_num)] at h
    linarith
  have hlt : Real.exp (3/2 : ℝ) < Real.exp (2*t) :=
    exp_three_halves_lt_five.trans_le hE
  have htime := Real.exp_lt_exp.mp hlt
  linarith

/-- A rational bound on `2 t exp(-2t)` valid past the new cutoff. -/
theorem fastLate_exp_bound {t u : ℝ} (hU : u = Real.exp (-2*t)) (hu : u ≤ 1/5) :
    2*t*u ≤ 13/40 := by
  have ht := fastLate_time hU hu
  by_cases hsmall : t ≤ 13/16
  · have hu0 : 0 ≤ u := (hU ▸ Real.exp_pos _).le
    have hmul := mul_le_mul hsmall hu hu0 (by norm_num : (0:ℝ) ≤ 13/16)
    nlinarith
  · have hy : 13/8 ≤ 2*t := by linarith
    have hlin : 40/13*(2*t) ≤ 5*(2*t-5/8) := by nlinarith
    have hexp0 : 1+(2*t-13/8) ≤ Real.exp (2*t-13/8) := by
      have hh := Real.add_one_le_exp (2*t-13/8)
      linarith
    have hprod0 : 5*(2*t-5/8) ≤ Real.exp (13/8 : ℝ)*Real.exp (2*t-13/8) := by
      have ha : 0 ≤ 2*t-5/8 := by linarith
      have hc : 5 ≤ Real.exp (13/8 : ℝ) := exp_thirteen_eighths_gt_five.le
      have h₁ := mul_le_mul_of_nonneg_right hc ha
      have h₂ := mul_le_mul_of_nonneg_left hexp0 (Real.exp_pos (13/8 : ℝ)).le
      nlinarith only [h₁,h₂]
    have he : Real.exp (13/8 : ℝ)*Real.exp (2*t-13/8) = Real.exp (2*t) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hExp : 40/13*(2*t) ≤ Real.exp (2*t) := by
      calc
        40/13*(2*t) ≤ 5*(2*t-5/8) := hlin
        _ ≤ Real.exp (13/8 : ℝ)*Real.exp (2*t-13/8) := hprod0
        _ = Real.exp (2*t) := he
    have hgoal : 2*t/Real.exp (2*t) ≤ 13/40 := by
      apply (div_le_iff₀ (Real.exp_pos (2*t))).2
      nlinarith [hExp]
    calc
      2*t*u = 2*t*Real.exp (-2*t) := by rw [hU]
      _ = 2*t/Real.exp (2*t) := by
        rw [show -2*t = -(2*t) by ring, Real.exp_neg]
        ring
      _ ≤ 13/40 := hgoal

theorem fastLate_covariance {t u β R B M : ℝ}
    (hU : u = Real.exp (-2*t)) (hu' : u ≤ 1/5) (hb : 0 < β)
    (hR : R = u^2 * Real.exp (-4*β*t))
    (hB : B = (u-R)/(1+2*β))
    (hM : M = u^2*Real.exp (-2*β*t)*(1-Real.exp (-2*β*t))/β) :
    1-u^2 ≤ 1-R ∧ 1-R ≤ 1 ∧ 1-R ≤ (1-u)*(1+u+2*β*u) ∧
    u*(1-u)/(1+2*β) ≤ B ∧ B ≤ u*(1-u) ∧ 0 ≤ M ∧ M ≤ (13/40)*u := by
  have hu : 0 < u := hU.symm ▸ Real.exp_pos _
  have ht : 0 < t := by linarith [fastLate_time hU hu']
  have hh := fastLate_exp_bound hU hu'
  have hts : 2*t*u ≤ 1-u := by nlinarith [hu']
  have h₁ : Real.exp (-4*β*t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg hb.le ht.le])
  have h₂ : Real.exp (-2*β*t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg hb.le ht.le])
  have hA : 1-u^2 ≤ 1-R := by
    rw [hR]
    nlinarith only [mul_le_mul_of_nonneg_left h₁ (sq_nonneg u)]
  have hA' : 1-R ≤ (1-u)*(1+u+2*β*u) := by
    rw [hR]
    nlinarith only [
      mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-4*β*t)) (sq_nonneg u),
      mul_le_mul_of_nonneg_left hts (by positivity : 0 ≤ 2*β*u)]
  refine ⟨hA,?_,hA',?_,?_,?_,?_⟩
  · rw [hR]
    exact sub_le_self _ (by positivity)
  · rw [hB]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [hR]
    nlinarith only [mul_le_mul_of_nonneg_left h₁ (sq_nonneg u)]
  · rw [hB, div_le_iff₀ (by positivity)]
    rw [hR]
    nlinarith only [
      mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-4*β*t)) (sq_nonneg u),
      mul_le_mul_of_nonneg_left hts (by positivity : 0 ≤ 2*β*u)]
  · rw [hM]
    exact div_nonneg (mul_nonneg (by positivity)
      (sub_nonneg.mpr h₂)) hb.le
  · rw [hM, div_le_iff₀ hb]
    have he : Real.exp (-2*β*t)*(1-Real.exp (-2*β*t)) ≤ 2*β*t := by
      nlinarith [Real.add_one_le_exp (-2*β*t),
        sq_nonneg (1-Real.exp (-2*β*t))]
    have hm := mul_le_mul_of_nonneg_left he (sq_nonneg u)
    have hmul := mul_le_mul_of_nonneg_left hh (mul_nonneg hb.le hu.le)
    nlinarith [hm,hmul]

theorem fastLateSlope_nonneg {β : ℝ} (hb : 0 ≤ β) (hb' : β ≤ 1/3) :
    0 ≤ fastLateSlope β := by
  unfold fastLateSlope
  have hden : 0 < 1+2*β := by positivity
  have h' : (3:ℝ)/5 ≤ 1/(1+2*β) := by
    rw [le_div_iff₀ hden]
    nlinarith [hb']
  have hn : 0 ≤ 1/(1+2*β)-13/32 := by norm_num at h' ⊢; linarith
  exact div_nonneg hn (by positivity)

theorem fastLateSlope_upper {β : ℝ} (hb : 0 ≤ β) :
    fastLateSlope β ≤ 19/32 := by
  unfold fastLateSlope
  have hn : 1/(1+2*β)-13/32 ≤ 19/32 := by
    have h : 1/(1+2*β) ≤ 1 := by
      simpa using one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1)
        (by nlinarith [hb] : 1 ≤ 1+2*β)
    linarith
  have hd : 1 ≤ 1+β/5 := by linarith
  rw [div_le_iff₀ (by positivity : (0:ℝ) < 1+β/5)]
  nlinarith [hn,hd]

theorem fastLate_mono {β x y : ℝ} (hb : 0 ≤ β) (hb' : β ≤ 1/3)
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1/5) :
    fastLateBracket β x ≤ fastLateBracket β y := by
  have hy0 := hx.trans hxy
  have hL : (3+β/2)*fastLateSlope β ≤ 2 := by
    have hs := fastLateSlope_upper hb
    nlinarith [hb']
  have hD (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1/5) :
      1+u+2*β*u ≤ 4/3 := by
    nlinarith [mul_le_mul_of_nonneg_right hb' hu]
  have hm : (1+x+2*β*x)*(1+y+2*β*y) ≤ (4/3)*(4/3) :=
    mul_le_mul (hD x hx (hxy.trans hy)) (hD y hy0 hy) (by positivity) (by norm_num)
  have hgain : 2*(y-x) ≤
      5*(1-x)/(2*(1+x+2*β*x)) - 5*(1-y)/(2*(1+y+2*β*y)) := by
    field_simp
    have hconst : 2*((1+x+2*β*x)*(1+y+2*β*y)) ≤ 5*(1+β) := by
      nlinarith [hm,hb]
    nlinarith only [hconst,hxy]
  unfold fastLateBracket
  linarith only [hgain, mul_le_mul_of_nonneg_right hL (sub_nonneg.mpr hxy)]

theorem fastLate_positive {β : ℝ} (hb : 0 ≤ β) (hb' : β ≤ 1/3) :
    0 < fastLatePolynomial β := by
  have ht : 0 ≤ 1141-314*β-64*β^2 := by nlinarith [hb']
  have hb4 : 0 ≤ β^4 := pow_nonneg hb 4
  have hbase : 0 < 22+803*β+4909*β^2+6543*β^3 := by positivity
  unfold fastLatePolynomial
  nlinarith [mul_nonneg ht hb4]

theorem fastLate_endpoint {β : ℝ} (hb : 0 ≤ β) (hb' : β ≤ 1/3) :
    (1+β)/(1+3*β) * fastLateBracket β (1/5) < 1+β/(1+β) := by
  have he :
      (1+β/(1+β) - (1+β)/(1+3*β)*fastLateBracket β (1/5)) *
      (64*(1+β)*(1+3*β)*(1+2*β)*(5+β)*(3+β)) = fastLatePolynomial β := by
    unfold fastLateBracket fastLateSlope fastLatePolynomial
    field_simp
    ring
  have hp := fastLate_positive hb hb'
  rw [← he] at hp
  exact sub_pos.mp (pos_of_mul_pos_left hp (by positivity))

theorem fastLate_source {β u j : ℝ} (hb : 0 ≤ β) (hb' : β ≤ 1/3)
    (hu : 0 ≤ u) (hu' : u ≤ 1/5) (hj' : j ≤ 1/(1+3*β)) :
    (1+β)*j*fastLateBracket β u < 1+β/(1+β) := by
  have h0 : 0 ≤ fastLateBracket β 0 := by
    unfold fastLateBracket
    simp only [zero_mul, mul_zero, sub_zero]
    have hs := fastLateSlope_nonneg hb hb'
    nlinarith
  have huB := h0.trans (fastLate_mono hb hb' (le_refl 0) hu hu')
  have hcoef : (1+β)*j ≤ (1+β)/(1+3*β) := by
    calc
      (1+β)*j ≤ (1+β)*(1/(1+3*β)) :=
        mul_le_mul_of_nonneg_left hj' (by positivity)
      _ = (1+β)/(1+3*β) := by ring
  apply lt_of_le_of_lt _ (fastLate_endpoint hb hb')
  exact mul_le_mul hcoef (fastLate_mono hb hb' hu hu' le_rfl) huB (by positivity)

theorem fastLate_physical {β t : ℝ} (hb : 0 ≤ β) (hb' : β ≤ 1/3)
    (hu : Real.exp (-2*t) ≤ 1/5) :
    (1+β)*Real.exp (-4*β*t)*fastLateBracket β (Real.exp (-2*t)) <
      1+β/(1+β) := by
  apply fastLate_source hb hb' (Real.exp_pos _).le hu
  rw [show -4*β*t = -(4*β*t) by ring, Real.exp_neg, inv_eq_one_div]
  have ht := fastLate_time (u := Real.exp (-2*t)) rfl hu
  have hden : 1+3*β ≤ Real.exp (4*β*t) := by
    have he := Real.add_one_le_exp (4*β*t)
    have ht' := mul_le_mul_of_nonneg_left ht.le (by positivity : 0 ≤ 4*β)
    linarith
  exact one_div_le_one_div_of_le (by positivity) hden

theorem fastLate_chord_constants {u s β B M L A : ℝ}
    (hu : 0 < u) (hu' : u ≤ 1/5) (hs : s = 1-u)
    (hb : 0 < β) (hb' : β ≤ 1/3)
    (hA : 1-u^2 ≤ A) (hA' : A ≤ s*(1+u+2*β*u))
    (hB : u*s/(1+2*β) ≤ B) (hB' : B ≤ u*s)
    (hm : 0 ≤ M) (hm' : M ≤ (13/40)*u)
    (hl : L = (s+β*B-B+M)/((s-B)*(s+β*B))) :
    1/s ≤ L ∧ s^2*L ≤ 1-u*fastLateSlope β ∧
      s^2/A ≥ s/(1+u+2*β*u) := by
  have hs0 : 0 < s := by rw [hs]; linarith
  have ha : 0 < A := by nlinarith [hA]
  have hB0 : 0 < B := lt_of_lt_of_le (by positivity) hB
  have hq : s^2 ≤ s-B := by rw [hs] at hB'; nlinarith
  have hq0 : 0 < s-B := lt_of_lt_of_le (by positivity) hq
  have hp : 0 < s+β*B := by positivity
  have hl0 : 1/s ≤ L := by
    rw [hl, div_le_div_iff₀ hs0 (by positivity)]
    nlinarith [mul_nonneg hs0.le hm, mul_nonneg hb.le (sq_nonneg B)]
  refine ⟨hl0,?_,?_⟩
  · have hM : M ≤ (13/32)*u*s := by
      rw [hs]
      nlinarith [hm',hu']
    have hL : 0 ≤ fastLateSlope β := fastLateSlope_nonneg hb.le hb'
    have hn : s+β*B ≤ s*(1+β/5) := by
      have hbu : B ≤ (1/5)*s := by nlinarith [hB',hu']
      nlinarith [mul_le_mul_of_nonneg_left hbu hb.le]
    have hl1 : u*fastLateSlope β*(s+β*B) ≤ B-M := by
      calc
        u*fastLateSlope β*(s+β*B) ≤
            u*fastLateSlope β*(s*(1+β/5)) :=
      mul_le_mul_of_nonneg_left hn (mul_nonneg hu.le hL)
        _ = u*s*(1/(1+2*β)-13/32) := by
          unfold fastLateSlope
          field_simp
        _ ≤ B-M := by
          have heq : u*s*(1/(1+2*β)-13/32) = u*s/(1+2*β)-13/32*u*s := by ring
          rw [heq]
          linarith [hB,hM]
    have hLnon : 0 ≤ L := (show 0 ≤ 1/s by positivity).trans hl0
    apply (mul_le_mul_of_nonneg_right hq hLnon).trans
    rw [hl, ← mul_div_assoc, div_le_iff₀ (mul_pos hq0 hp)]
    nlinarith [mul_le_mul_of_nonneg_left hl1 hq0.le]
  · rw [ge_iff_le, div_le_div_iff₀ (by positivity) ha]
    nlinarith [hA']

private theorem fastLate_slope_floor {e u A L : ℝ} (he : 0 ≤ e) (he' : e ≤ 1/4)
    (hu : 0 ≤ u) (hu' : u ≤ 1/5) (ha : 0 < A) (ha' : A ≤ 1)
    (hl : 1/(1-u) ≤ L) : 3+2*u ≤ chordSlope e A L := by
  have h : 1+u ≤ 1/(1-u) := by
    rw [le_div_iff₀ (by linarith : 0 < 1-u)]
    nlinarith [sq_nonneg u]
  have hl' := mul_le_mul_of_nonneg_left (h.trans hl) (by linarith : 0 ≤ 3-5*e/2)
  have h1 : 5*e/2 ≤ 5*e/(2*A) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  unfold chordSlope
  have h2 := mul_le_mul_of_nonneg_right he' hu
  have hcoef : 3+2*u ≤ (3-5*e/2)*(1+u)+5*e/2 := by
    nlinarith [h2]
  calc
    3+2*u ≤ (3-5*e/2)*(1+u)+5*e/2 := hcoef
    _ ≤ (3-5*e/2)*L+5*e/(2*A) := by linarith [hl',h1]

private theorem fastLate_slope_test {u A l : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1/5)
    (ha : 1-u^2 ≤ A) (hl : 3+2*u ≤ l) :
    3*A+5/2*(1-A) ≤ l*A^2 := by
  by_cases hc : A ≤ 1
  · have h0 : 0 ≤ 1-u^2 := by nlinarith
    have h1 := mul_le_mul hl ((sq_le_sq₀ h0 (h0.trans ha)).mpr ha)
      (sq_nonneg _) (by linarith : 0 ≤ l)
    have h2 : 3 ≤ (3+2*u)*(1-u^2)^2 := by
      have h3 : 0 ≤ 2-6*u-4*u^2 := by nlinarith [hu']
      nlinarith only [mul_nonneg hu h3, mul_nonneg (by linarith : 0 ≤ 3+2*u)
        (by positivity : 0 ≤ u^4)]
    linarith
  have h1 := mul_le_mul_of_nonneg_right hl (sq_nonneg A)
  nlinarith [mul_nonneg hu (sq_nonneg A)]

private theorem fastLate_chord {e u A L y I : ℝ} (he : 0 ≤ e) (he' : e ≤ 1/4)
    (hu : 0 ≤ u) (hu' : u ≤ 1/5) (ha : 1-u^2 ≤ A) (ha' : A ≤ 1)
    (hl : 1/(1-u) ≤ L) (hy : 0 ≤ y) (hy' : e*y ≤ 1)
    (hI : 1/(A+(1-A)*y) ≤ I) (hI' : I ≤ L) :
    (3*y-5/2)*I ≤ chordSlope e A L*y-5/(2*A) := by
  have ha0 : 0 < A := by nlinarith
  have hsl := fastLate_slope_floor he he' hu hu' ha0 ha' hl
  have hs := fastLate_slope_test hu hu' ha hsl
  have hp : 0 ≤ 1-A := sub_nonneg.mpr ha'
  rcases le_total 0 (3*y-5/2) with h|h
  · apply (mul_le_mul_of_nonneg_left hI' h).trans
    have hla : 1/A ≤ L :=
      (one_div_le_one_div_of_le (by linarith : 0 < 1-u) (by nlinarith : 1-u ≤ A)).trans hl
    have hmain := mul_nonneg (sub_nonneg.mpr hy') (sub_nonneg.mpr hla)
    unfold chordSlope
    rw [show 5*e/(2*A) = (5/2)*e*(1/A) by ring,
      show 5/(2*A) = (5/2)*(1/A) by ring]
    linarith
  apply (mul_le_mul_of_nonpos_left hI h).trans
  have hpos : 0 ≤ chordSlope e A L := by linarith
  have hp' : 0 < A+(1-A)*y := add_pos_of_pos_of_nonneg ha0 (mul_nonneg hp hy)
  have h1 := mul_le_mul_of_nonneg_right hs hy
  have h2 := mul_nonneg (mul_nonneg (mul_nonneg hpos ha0.le) hp) (sq_nonneg y)
  field_simp
  linarith

theorem fastLate_chord_sum {d : ℕ} (hd : 4 ≤ d) (T I : Fin d → ℝ) {u A L : ℝ}
    (hu : 0 ≤ u) (hu' : u ≤ 1/5) (ha : 1-u^2 ≤ A) (ha' : A ≤ 1)
    (hl : 1/(1-u) ≤ L) (hT : ∀ i, 0 ≤ T i) (ht : ∑ i, T i = d)
    (hI : ∀ i, 1/(A+(1-A)*T i) ≤ I i) (hI' : ∀ i, I i ≤ L) :
    (∑ i, (3*T i-5/2)*I i) ≤
      (3*(d:ℝ)-5/2)*L - ((d:ℝ)-1)*5/(2*A) := by
  have hd' : 4 ≤ (d:ℝ) := by exact_mod_cast hd
  have hd0 : 0 < (d:ℝ) := by linarith
  have ha0 : 0 < A := by nlinarith
  have he : 1/(d:ℝ) ≤ 1/4 := one_div_le_one_div_of_le (by norm_num) hd'
  have hmax (i : Fin d) : 1/(d:ℝ) * T i ≤ 1 := by
    have h := Finset.single_le_sum (f := T) (fun j _ => hT j) (Finset.mem_univ i)
    rw [ht] at h
    field_simp
    exact h
  apply (Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    fastLate_chord (by positivity) he hu hu' ha ha' hl (hT i) (hmax i) (hI i) (hI' i))).trans
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ht, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold chordSlope
  apply le_of_eq
  field_simp
  ring

theorem fastLate_directional {d : ℕ} (hd : 4 ≤ d) (T I : Fin d → ℝ)
    {t u A L β : ℝ}
    (he : u = Real.exp (-2*t)) (hb : β = 1/((d:ℝ)-1))
    (hu' : u ≤ 1/5) (ha : 1-u^2 ≤ A) (ha' : A ≤ 1)
    (hl : 1/(1-u) ≤ L) (hT : ∀ i, 0 ≤ T i) (ht : ∑ i, T i = d)
    (hI : ∀ i, 1/(A+(1-A)*T i) ≤ I i) (hI' : ∀ i, I i ≤ L)
    (hplus : (1-u)^2*L ≤ 1-u*fastLateSlope β)
    (hminus : (1-u)^2/A ≥ (1-u)/(1+u+2*β*u)) :
    (1+β)*β*Real.exp (-4*β*t)*(1-u)^2 * (∑ i, (3*T i-5/2)*I i) <
      1+1/(d:ℝ) := by
  have hd' : 4 ≤ (d:ℝ) := by exact_mod_cast hd
  have hd0 : 0 < (d:ℝ)-1 := by linarith
  have hu : 0 < u := he.symm ▸ Real.exp_pos _
  have hb0 : 0 < β := by rw [hb]; positivity
  have hb' : β ≤ 1/3 := by
    rw [hb]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hq : β*((d:ℝ)-1) = 1 := by rw [hb]; field_simp
  have hquot : β/(1+β) = 1/(d:ℝ) := by
    have hp : 0 < (d:ℝ) := by linarith
    field_simp
    linarith
  have hend := fastLate_physical hb0.le hb' (show Real.exp (-2*t) ≤ 1/5 by rwa [← he])
  rw [← he,hquot] at hend
  have hsum := fastLate_chord_sum hd T I hu.le hu' ha ha' hl hT ht hI hI'
  have hmain : β*(1-u)^2 * (∑ i, (3*T i-5/2)*I i) ≤ fastLateBracket β u := by
    apply (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ β*(1-u)^2)).trans
    have he' : β*(1-u)^2*((3*(d:ℝ)-5/2)*L-((d:ℝ)-1)*5/(2*A)) =
        (3+β/2)*((1-u)^2*L) - 5/2*((1-u)^2/A) := by
      rw [show β*(1-u)^2*((3*(d:ℝ)-5/2)*L-((d:ℝ)-1)*5/(2*A)) =
        (3*(β*((d:ℝ)-1))+β/2)*((1-u)^2*L) -
          (β*((d:ℝ)-1))*5/2*((1-u)^2/A) by ring, hq]
      ring
    rw [he']
    unfold fastLateBracket
    rw [show 5*(1-u)/(2*(1+u+2*β*u)) = 5/2*((1-u)/(1+u+2*β*u)) by field_simp]
    linarith only [mul_le_mul_of_nonneg_left hplus (by positivity : 0 ≤ 3+β/2),hminus]
  apply lt_of_le_of_lt _ hend
  convert mul_le_mul_of_nonneg_left hmain
    (show 0 ≤ (1+β)*Real.exp (-4*β*t) by positivity) using 1
  ring

theorem fastLate_physical_source {d : ℕ} (hd : 4 ≤ d) (T I : Fin d → ℝ)
    {t u β R B M L : ℝ}
    (hU : u = Real.exp (-2*t)) (hu' : u ≤ 1/5) (hβ : β = 1/((d:ℝ)-1))
    (hR : R = u^2*Real.exp (-4*β*t))
    (hB : B = (u-R)/(1+2*β))
    (hM : M = u^2*Real.exp (-2*β*t)*(1-Real.exp (-2*β*t))/β)
    (hL : L = (1-u+β*B-B+M)/((1-u-B)*(1-u+β*B)))
    (hT : ∀ i, 0 ≤ T i) (ht : ∑ i, T i = d)
    (hI : ∀ i, 1/(1-R+R*T i) ≤ I i) (hI' : ∀ i, I i ≤ L) :
    (1+β)*β*Real.exp (-4*β*t)*(1-u)^2 * (∑ i, (3*T i-5/2)*I i) <
      1+1/(d:ℝ) := by
  have hd' : 4 ≤ (d:ℝ) := by exact_mod_cast hd
  have hu : 0 < u := hU.symm ▸ Real.exp_pos _
  have hb0 : 0 < β := by
    rw [hβ]
    exact one_div_pos.mpr (by linarith [hd'])
  have hb' : β ≤ 1/3 := by
    rw [hβ]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  obtain ⟨ha,ha',ha'',hB0,hB1,hM0,hM1⟩ :=
    fastLate_covariance hU hu' hb0 hR hB hM
  obtain ⟨hL0,hL1,hL2⟩ := fastLate_chord_constants hu hu' rfl hb0 hb' ha ha''
    hB0 hB1 hM0 hM1 hL
  exact fastLate_directional hd T I hU hβ hu' ha ha' hL0 hT ht
    (fun i => by rw [sub_sub_cancel]; exact hI i) hI' hL1 hL2

/-- The barrier argument can now start at scale `4/5` if the same genuine
directional slice input is available there. -/
theorem fastLate_barrier {d : ℕ} (hd : 4 ≤ d) (G D : ℝ → ℝ) {x w : ℝ}
    (hx : 4/5 ≤ x) (hw : 1 ≤ w)
    (hc : ContinuousOn G (Icc (4/5) x))
    (hdiff : ∀ r ∈ Ioo (4/5) x, HasDerivAt G (D r) r)
    (hinput : ∀ r ∈ Ioo (4/5) x, DirectionalInput d r (G r) (D r))
    (hi : G (4/5) ≤ (4/5)*w) : G x ≤ x*w := by
  have hb : 0 ≤ 1/(d:ℝ) := by positivity
  have hstep (r : ℝ) (hr : r ∈ Ioo (4/5) x) :
      D r ≤ 1+1/(d:ℝ) - 1/(d:ℝ)*(G r/r)^2 := by
    obtain ⟨t,u,β,R,B,M,L,T,I,he,hx',hβ,hR,hB,hM,hL,hT,ht,hI,hI',hg⟩ := hinput r hr
    have hu : u ≤ 1/5 := by linarith [hr.1]
    have h := fastLate_physical_source hd T I he hu hβ hR hB hM hL hT ht hI hI'
    rw [← hx'] at h
    linarith only [hg,h]
  have h := slab G D (by norm_num) hx (show 0 ≤ w by linarith) hb hc hdiff hi hstep
  have hn : 1+1/(d:ℝ)-w-1/(d:ℝ)*w^2 ≤ 0 := by
    have hs : 1 ≤ w^2 := by nlinarith
    nlinarith only [hw,mul_le_mul_of_nonneg_left hs hb]
  rwa [max_eq_right hn,mul_zero,add_zero] at h

#print axioms fastLate_barrier
end
end Landau.Sharp
