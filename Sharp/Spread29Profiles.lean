module
public import Sharp.Spread29Continue

@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff Interval
open Landau.Dynamics
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

def spread29SourceA (s : ℝ) := 7/20-(5/2)*(s-1/2)
def spread29SourceB (s : ℝ) := 7/25-(8/5)*(s-2/5)
def spread29AccumA (t : ℝ) :=
  (7/20)*(scale t-1/2)-(5/4)*(scale t-1/2)^2
def spread29AccumB (t : ℝ) :=
  (7/25)*(scale t-2/5)-(4/5)*(scale t-2/5)^2

private theorem scale_mono {a b : ℝ} (hab : a ≤ b) : scale a ≤ scale b := by
  unfold scale
  have he : Real.exp (-2*b) ≤ Real.exp (-2*a) :=
    Real.exp_le_exp.mpr (by nlinarith)
  linarith

private theorem accumA_props {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hsa : scale a = 1/2) (hsb : scale b ≤ 5/8) :
    AbsolutelyContinuousOnInterval spread29AccumA a b ∧
    (∀ᵐ t : ℝ, t ∈ Icc a b →
      deriv spread29AccumA t = 2*Real.exp (-2*t)*spread29SourceA (scale t)) ∧
    (∀ t ∈ Icc a b, 0 ≤ spread29AccumA t) ∧
    spread29AccumA a = 0 ∧ spread29AccumA b/scale b ≤ 1/20 := by
  have hslo : 1/2 ≤ scale b := by rw [← hsa]; exact scale_mono hab
  have hac : AbsolutelyContinuousOnInterval spread29AccumA a b := by
    apply ContDiffOn.absolutelyContinuousOnInterval
    unfold spread29AccumA scale
    fun_prop
  have hderivPoint (t : ℝ) :
      deriv spread29AccumA t = 2*Real.exp (-2*t)*spread29SourceA (scale t) := by
    have hs := Chord.scale_ode t
    have hx := hs.sub_const (1/2)
    have h1 := hx.const_mul (7/20)
    have h2 := (hx.pow 2).const_mul (5/4)
    have hH := h1.sub h2
    have hH' : HasDerivAt spread29AccumA
        (2*Real.exp (-2*t)*spread29SourceA (scale t)) t := by
      convert hH using 1
      · funext u
        rfl
      · simp [spread29SourceA, scale]
        ring
    exact hH'.deriv
  have hderiv : ∀ᵐ t : ℝ, t ∈ Icc a b →
      deriv spread29AccumA t = 2*Real.exp (-2*t)*spread29SourceA (scale t) :=
    Filter.Eventually.of_forall (fun t _ => hderivPoint t)
  have hnonneg : ∀ t ∈ Icc a b, 0 ≤ spread29AccumA t := by
    intro t ht
    have hs : 1/2 ≤ scale t ∧ scale t ≤ 5/8 := by
      constructor
      · rw [← hsa]
        exact scale_mono ht.1
      · exact (scale_mono ht.2).trans hsb
    let x := scale t-1/2
    have hx0 : 0 ≤ x := by dsimp [x]; linarith [hs.1]
    have hx1 : x ≤ 1/8 := by dsimp [x]; linarith [hs.2]
    have hcoef : 0 ≤ 7/20-(5/4)*x := by nlinarith [hx1]
    change 0 ≤ (7/20)*(scale t-1/2)-(5/4)*(scale t-1/2)^2
    nlinarith [mul_nonneg hx0 hcoef]
  have hstart : spread29AccumA a = 0 := by simp [spread29AccumA, hsa]
  have hbudget : spread29AccumA b/scale b ≤ 1/20 := by
    have hs : 1/2 ≤ scale b ∧ scale b ≤ 5/8 := ⟨hslo,hsb⟩
    let x := scale b-1/2
    have hx0 : 0 ≤ x := by dsimp [x]; linarith [hs.1]
    have hx1 : x ≤ 1/8 := by dsimp [x]; linarith [hs.2]
    have hpoly : (7/20)*x-(5/4)*x^2 ≤ (1/2+x)/20 := by
      nlinarith [sq_nonneg (x-3/20)]
    have hnum : spread29AccumA b ≤ scale b/20 := by
      change (7/20)*(scale b-1/2)-(5/4)*(scale b-1/2)^2 ≤ scale b/20
      have heq : scale b = 1/2+x := by dsimp [x]; ring
      rw [heq]
      nlinarith [hpoly]
    have hscale : 0 < scale b := (scale_range (ha.trans_le hab)).1
    exact (div_le_iff₀ hscale).2 (by simpa [div_eq_mul_inv, mul_comm] using hnum)
  exact ⟨hac,hderiv,hnonneg,hstart,hbudget⟩

private theorem accumB_props {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hsa : scale a = 2/5) (hsb : scale b ≤ 5/8) :
    AbsolutelyContinuousOnInterval spread29AccumB a b ∧
    (∀ᵐ t : ℝ, t ∈ Icc a b →
      deriv spread29AccumB t = 2*Real.exp (-2*t)*spread29SourceB (scale t)) ∧
    (∀ t ∈ Icc a b, 0 ≤ spread29AccumB t) ∧
    spread29AccumB a = 0 ∧ spread29AccumB b/scale b ≤ 1/20 := by
  have hslo : 2/5 ≤ scale b := by rw [← hsa]; exact scale_mono hab
  have hac : AbsolutelyContinuousOnInterval spread29AccumB a b := by
    apply ContDiffOn.absolutelyContinuousOnInterval
    unfold spread29AccumB scale
    fun_prop
  have hderivPoint (t : ℝ) :
      deriv spread29AccumB t = 2*Real.exp (-2*t)*spread29SourceB (scale t) := by
    have hs := Chord.scale_ode t
    have hx := hs.sub_const (2/5)
    have h1 := hx.const_mul (7/25)
    have h2 := (hx.pow 2).const_mul (4/5)
    have hH := h1.sub h2
    have hH' : HasDerivAt spread29AccumB
        (2*Real.exp (-2*t)*spread29SourceB (scale t)) t := by
      convert hH using 1
      · funext u
        rfl
      · simp [spread29SourceB, scale]
        ring
    exact hH'.deriv
  have hderiv : ∀ᵐ t : ℝ, t ∈ Icc a b →
      deriv spread29AccumB t = 2*Real.exp (-2*t)*spread29SourceB (scale t) :=
    Filter.Eventually.of_forall (fun t _ => hderivPoint t)
  have hnonneg : ∀ t ∈ Icc a b, 0 ≤ spread29AccumB t := by
    intro t ht
    have hs : 2/5 ≤ scale t ∧ scale t ≤ 5/8 := by
      constructor
      · rw [← hsa]
        exact scale_mono ht.1
      · exact (scale_mono ht.2).trans hsb
    let x := scale t-2/5
    have hx0 : 0 ≤ x := by dsimp [x]; linarith [hs.1]
    have hx1 : x ≤ 9/40 := by dsimp [x]; linarith [hs.2]
    have hcoef : 0 ≤ 7/25-(4/5)*x := by nlinarith [hx1]
    change 0 ≤ (7/25)*(scale t-2/5)-(4/5)*(scale t-2/5)^2
    nlinarith [mul_nonneg hx0 hcoef]
  have hstart : spread29AccumB a = 0 := by simp [spread29AccumB, hsa]
  have hbudget : spread29AccumB b/scale b ≤ 1/20 := by
    have hs : 2/5 ≤ scale b ∧ scale b ≤ 5/8 := ⟨hslo,hsb⟩
    let x := scale b-2/5
    have hx0 : 0 ≤ x := by dsimp [x]; linarith [hs.1]
    have hx1 : x ≤ 9/40 := by dsimp [x]; linarith [hs.2]
    have hpoly : (7/25)*x-(4/5)*x^2 ≤ (2/5+x)/20 := by
      nlinarith [sq_nonneg (x-23/160)]
    have hnum : spread29AccumB b ≤ scale b/20 := by
      change (7/25)*(scale b-2/5)-(4/5)*(scale b-2/5)^2 ≤ scale b/20
      have heq : scale b = 2/5+x := by dsimp [x]; ring
      rw [heq]
      nlinarith [hpoly]
    have hscale : 0 < scale b := (scale_range (ha.trans_le hab)).1
    exact (div_le_iff₀ hscale).2 (by simpa [div_eq_mul_inv, mul_comm] using hnum)
  exact ⟨hac,hderiv,hnonneg,hstart,hbudget⟩

/-- First prescribed signed source profile on the band `[1/2,5/8]`. -/
theorem spread29_first {d : ℕ} {ν : Curve d} (hv : MomentFlow ν)
    (hd : 2 ≤ d) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hsa : scale a = 1/2) (hsb : scale b ≤ 5/8)
    (hstart : ScaledD ν a ≤ (d:ℝ)+19/20)
    (hcost : ∀ x ∈ Icc a b, ∀ n,
      Regular (flowLog ν (regR n) (regS n) x) →
      (d:ℝ)+19/20 ≤ sliceValue ν n x →
      sliceCost ν n x ≤ 19/20+(19/20)^2/(d:ℝ)+spread29SourceA (scale x)) :
    ScaledD ν b ≤ (d:ℝ)+1 := by
  obtain ⟨hac,hderiv,hnonneg,hzero,hbudget⟩ := accumA_props ha hab hsa hsb
  have hbudget' : spread29AccumA b/scale b ≤ 1-(19:ℝ)/20 := by
    norm_num at hbudget ⊢
    exact hbudget
  exact spread29_flow hv hd ha hab (by norm_num) hstart spread29AccumA
    (fun t => spread29SourceA (scale t)) hac hderiv hnonneg hzero hbudget' hcost

/-- Second prescribed signed source profile on the band `[2/5,5/8]`. -/
theorem spread29_second {d : ℕ} {ν : Curve d} (hv : MomentFlow ν)
    (hd : 2 ≤ d) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hsa : scale a = 2/5) (hsb : scale b ≤ 5/8)
    (hstart : ScaledD ν a ≤ (d:ℝ)+19/20)
    (hcost : ∀ x ∈ Icc a b, ∀ n,
      Regular (flowLog ν (regR n) (regS n) x) →
      (d:ℝ)+19/20 ≤ sliceValue ν n x →
      sliceCost ν n x ≤ 19/20+(19/20)^2/(d:ℝ)+spread29SourceB (scale x)) :
    ScaledD ν b ≤ (d:ℝ)+1 := by
  obtain ⟨hac,hderiv,hnonneg,hzero,hbudget⟩ := accumB_props ha hab hsa hsb
  have hbudget' : spread29AccumB b/scale b ≤ 1-(19:ℝ)/20 := by
    norm_num at hbudget ⊢
    exact hbudget
  exact spread29_flow hv hd ha hab (by norm_num) hstart spread29AccumB
    (fun t => spread29SourceB (scale t)) hac hderiv hnonneg hzero hbudget' hcost

end
end Landau.Sharp
