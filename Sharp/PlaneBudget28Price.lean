module
public import Sharp.PlaneBudget28Bridge

@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval
noncomputable section
set_option autoImplicit false

namespace PlaneAxis

def linB (x : ℝ) := (linU x-linR x)/3
def linM (x : ℝ) := (linU x)^3-linR x
def linBandMinus (x : ℝ) := linS x-linB x
def linBandPlus (x : ℝ) := linS x+linB x
def linParNum (x : ℝ) := linC x*(linS x+linM x)-linBandMinus x*linBandPlus x
def linPerpNum (x : ℝ) := linE x*(linS x-linM x)-linBandMinus x*linBandPlus x
def linAnScaled (x : ℝ) := 4*x*((linU x)^2-linR x)
def linDnScaled (x : ℝ) := 4*x*linR x
def linGapNum (x : ℝ) := 3*x*linU x*linC x*linE x -
  linAnScaled x*linS x*linE x-linDnScaled x*linS x*linC x
def linGap (x : ℝ) := linGapNum x/(linC x*linE x)
def linHotExcess (x : ℝ) := linParNum x/(linBandMinus x*linBandPlus x*linC x)
def linColdExcess (x : ℝ) := linPerpNum x/(linBandMinus x*linBandPlus x*linE x)
def linInfoMargin (x y : ℝ) :=
  linGapNum x^2*linBandMinus x*linBandPlus x -
    4*linParNum x*linPactual x y*(linS x)^2*linC x*linE x^2 -
    (4/3:ℝ)*linPerpNum x*linQactual x y*(linS x)^2*linC x^2*linE x

theorem rank_one_positive_denominators {x : ℝ} (hx : 0 < x) (hx1 : x < 1) :
    0 < linBandMinus x ∧ 0 < linBandPlus x ∧ 0 < linC x ∧ 0 < linE x := by
  let z : ℝ := 1-x
  have hz0 : 0 < z := by dsimp [z]; linarith
  have hz1 : z < 1 := by dsimp [z]; linarith
  have hz2 : 0 ≤ z := hz0.le
  have hz2lt : z^2 < 1 := pow_lt_one₀ hz2 hz1 (by norm_num)
  have hz4lt : z^4 < 1 := pow_lt_one₀ hz2 hz1 (by norm_num)
  have hz6lt : z^6 < 1 := pow_lt_one₀ hz2 hz1 (by norm_num)
  have hz8lt : z^8 < 1 := pow_lt_one₀ hz2 hz1 (by norm_num)
  have hCeq : linC x = (1-z^4)^2 := by
    unfold linC linR linU
    dsimp [z]
    ring
  have hEeq : linE x = 1-z^8 := by
    unfold linE linR
    dsimp [z]
  have hmeq : linBandMinus x = (1-z^2)*(3-z^2-z^4-z^6)/3 := by
    unfold linBandMinus linS linB linU linR
    dsimp [z]
    ring
  have hpeq : linBandPlus x = (1-z^2)*(z^6+z^4+z^2+3)/3 := by
    unfold linBandPlus linS linB linU linR
    dsimp [z]
    ring
  have hfactor : 0 < 3-z^2-z^4-z^6 := by linarith
  have hminus : 0 < linBandMinus x := by
    rw [hmeq]
    positivity
  have hplus : 0 < linBandPlus x := by
    rw [hpeq]
    positivity
  have hCpos : 0 < linC x := by
    rw [hCeq]
    exact sq_pos_of_ne_zero (sub_ne_zero.mpr (ne_of_gt hz4lt))
  have hEpos : 0 < linE x := by rw [hEeq]; linarith
  exact ⟨hminus,hplus,hCpos,hEpos⟩

theorem rank_one_coordinate_polynomials {t x : ℝ} (hx : x = chi t) :
    u t = linU x ∧ R t = linR x ∧ s t = linS x ∧
      B t = linB x ∧ M t = linM x := by
  have hz : Real.exp (-t) = 1-x := by
    rw [hx]
    unfold chi
    ring
  have hu : Real.exp (-2*t) = (1-x)^2 := by
    calc
      Real.exp (-2*t) = Real.exp ((-t)+(-t)) := by congr 1; ring
      _ = Real.exp (-t)*Real.exp (-t) := Real.exp_add _ _
      _ = (1-x)^2 := by rw [hz]; ring
  have hR : Real.exp (-8*t) = (1-x)^8 := by
    calc
      Real.exp (-8*t) = Real.exp ((-2*t)+(-2*t)+(-2*t)+(-2*t)) := by congr 1; ring
      _ = Real.exp (-2*t)^4 := by rw [Real.exp_add,Real.exp_add,Real.exp_add]; ring
      _ = (1-x)^8 := by rw [hu]; ring
  have hu' : u t = linU x := by simpa [u,linU] using hu
  have hR' : R t = linR x := by simpa [R,linR] using hR
  have hs' : s t = linS x := by simp [s,linS,hu']
  have hB' : B t = linB x := by simp [B,linB,hu',hR']
  have hM' : M t = linM x := by simp [M,linM,hu',hR']
  exact ⟨hu',hR',hs',hB',hM'⟩

theorem rank_one_chord_excess_coordinates {μ : Measure (Space 2)} {t x : ℝ}
    (hh : diffusivity μ 0 = 0) (hc : diffusivity μ 1 = 2)
    (hx : x = chi t) (hbm : linBandMinus x ≠ 0) (hbp : linBandPlus x ≠ 0)
    (hC : linC x ≠ 0) (hE : linE x ≠ 0) :
    chordInfo μ 0 2 t 0-1/C t = linHotExcess x ∧
    chordInfo μ 0 2 t 1-1/E t = linColdExcess x := by
  obtain ⟨hu,hR,hs,hB,hM⟩ := rank_one_coordinate_polynomials hx
  have hh' : diffusivity μ (⟨0,by omega⟩ : Fin 2) = 0 := by simpa using hh
  have hc' : diffusivity μ (⟨1,by omega⟩ : Fin 2) = 2 := by simpa using hc
  have hch : chordInfo μ 0 2 t 0 = (s t+M t)/((s t-B t)*(s t+B t)) := by
    simpa using chord_hot hh' t
  have hcc : chordInfo μ 0 2 t 1 = (s t-M t)/((s t-B t)*(s t+B t)) := by
    simpa using chord_cold hc' t
  have hCt : C t = linC x := by
    unfold C
    rw [hu,hR]
    rfl
  have hEt : E t = linE x := by
    unfold E
    rw [hR]
    rfl
  have hband : linS x^2-linB x^2 ≠ 0 := by
    have hp : (linS x-linB x)*(linS x+linB x) ≠ 0 := by
      simpa [linBandMinus,linBandPlus] using mul_ne_zero hbm hbp
    intro hzero
    apply hp
    rw [show (linS x-linB x)*(linS x+linB x)=linS x^2-linB x^2 by ring,hzero]
  have hm : linS x-linB x ≠ 0 := by simpa [linBandMinus] using hbm
  have hp : linS x+linB x ≠ 0 := by simpa [linBandPlus] using hbp
  constructor
  · rw [hch]
    unfold linHotExcess linParNum linBandMinus linBandPlus
    rw [hs,hB,hM,hCt]
    field_simp [hm,hp,hC,hband]
  · rw [hcc]
    unfold linColdExcess linPerpNum linBandMinus linBandPlus
    rw [hs,hB,hM,hEt]
    field_simp [hm,hp,hE,hband]

theorem rank_one_gap_projection {μ : Measure (Space 2)} {t x : ℝ}
    (hh : diffusivity μ 0 = 0) (hc : diffusivity μ 1 = 2)
    (hx : x = chi t) (hC : linC x ≠ 0) (hE : linE x ≠ 0) :
    linGap x = 3*x*u t - s t*(x*clockProjection μ t 0+x*clockProjection μ t 1) := by
  obtain ⟨hu,hR,hs,_,_⟩ := rank_one_coordinate_polynomials hx
  have hCt : C t = linC x := by unfold C; rw [hu,hR]; rfl
  have hEt : E t = linE x := by unfold E; rw [hR]; rfl
  have hpH := projection_hot (μ:=μ) (t:=t) (by omega) hh
  have hpC := projection_cold (μ:=μ) (t:=t) (by omega) hc
  have hpH' : x*clockProjection μ t 0 = linAnScaled x/linC x := by
    rw [← hx,hu,hR,hCt] at hpH
    simpa [linAnScaled] using hpH
  have hpC' : x*clockProjection μ t 1 = linDnScaled x/linE x := by
    rw [← hx,hR,hEt] at hpC
    simpa [linDnScaled] using hpC
  rw [hpH',hpC']
  unfold linGap linGapNum
  rw [← hs,hu]
  field_simp [hC,hE]
  ring

theorem linInfoMargin_identity (x y : ℝ)
    (hbm : linBandMinus x ≠ 0) (hbp : linBandPlus x ≠ 0)
    (hC : linC x ≠ 0) (hE : linE x ≠ 0) :
    linInfoMargin x y = (linBandMinus x*linBandPlus x*linC x^2*linE x^2)*
      (linGap x^2-4*(linS x)^2*linHotExcess x*linPactual x y-
        (4/3:ℝ)*(linS x)^2*linColdExcess x*linQactual x y) := by
  unfold linInfoMargin linGap linHotExcess linColdExcess
  field_simp [hbm,hbp,hC,hE]

/-- A positive cleared information margin gives a weighted Cauchy bound for
the two square-root terms in the rank-one price identity. -/
theorem lin_price_sqrt_budget (x y : ℝ)
    (hs : 0 ≤ linS x) (hg : 0 ≤ linGap x)
    (hhot : 0 ≤ linHotExcess x*linPactual x y)
    (hcold : 0 ≤ linColdExcess x*linQactual x y)
    (hmargin : 0 ≤ linInfoMargin x y)
    (hbm : 0 < linBandMinus x) (hbp : 0 < linBandPlus x)
    (hC : 0 < linC x) (hE : 0 < linE x) :
    linS x*Real.sqrt (linHotExcess x*linPactual x y) +
      linS x*Real.sqrt (linColdExcess x*linQactual x y) ≤ linGap x := by
  have hfactor : 0 < linBandMinus x*linBandPlus x*linC x^2*linE x^2 :=
    mul_pos (mul_pos (mul_pos hbm hbp) (sq_pos_of_pos hC)) (sq_pos_of_pos hE)
  have hmargin' : linGap x^2-4*(linS x)^2*linHotExcess x*linPactual x y-
        (4/3:ℝ)*(linS x)^2*linColdExcess x*linQactual x y ≥ 0 := by
    have heq := linInfoMargin_identity x y hbm.ne' hbp.ne' hC.ne' hE.ne'
    rw [heq] at hmargin
    exact (mul_nonneg_iff_of_pos_left hfactor).mp hmargin
  have ha : 0 ≤ linS x*Real.sqrt (linHotExcess x*linPactual x y) :=
    mul_nonneg hs (Real.sqrt_nonneg _)
  have hb : 0 ≤ linS x*Real.sqrt (linColdExcess x*linQactual x y) :=
    mul_nonneg hs (Real.sqrt_nonneg _)
  have ha2 : (linS x*Real.sqrt (linHotExcess x*linPactual x y))^2 =
      (linS x)^2*linHotExcess x*linPactual x y := by
    rw [mul_pow,Real.sq_sqrt hhot]
    ring
  have hb2 : (linS x*Real.sqrt (linColdExcess x*linQactual x y))^2 =
      (linS x)^2*linColdExcess x*linQactual x y := by
    rw [mul_pow,Real.sq_sqrt hcold]
    ring
  nlinarith [sq_nonneg (linS x*Real.sqrt (linHotExcess x*linPactual x y) -
      (linS x*Real.sqrt (linColdExcess x*linQactual x y))/3)]

end PlaneAxis
end
end Landau.Sharp
