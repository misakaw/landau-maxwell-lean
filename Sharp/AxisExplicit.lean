module
public import Sharp.ClockAxisLimit

@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000

variable {d : ℕ} {μ : Measure (Space d)}

def clockAxisG (d : ℕ) : ℝ := 2 + (order d)⁻¹

/-- The coordinatewise integrand in the explicit formula for the axis speed.
The final covariance correction is inside the outer factor `2`. -/
def clockAxisJ (μ : Measure (Space d)) (i : Fin d) (t x : ℝ) : ℝ :=
  2 * Real.exp (2 * clockAxisG d * t * (x-1)) *
    (((1/(2*Real.sqrt t) + clockAxisG d*(x-1)*Real.sqrt t) *
        Real.sqrt (prescribed μ (t*x) i) +
        Real.sqrt t * clockRootD μ i t x)^2 +
      (x-1) * prescribed μ (t*x) i / (2*order d))

theorem clockAxisJ_continuousOn (hd : 2 ≤ d) (hs : Standard μ)
    (i : Fin d) {t : ℝ} (ht : 0 < t) :
    ContinuousOn (clockAxisJ μ i t) (Icc (0:ℝ) 1) := by
  have hM : Continuous (fun x : ℝ => prescribed μ (t*x) i) :=
    (prescribed_cont μ i).comp (continuous_const.mul continuous_id)
  have hroot : Continuous (fun x : ℝ => Real.sqrt (prescribed μ (t*x) i)) := hM.sqrt
  have hp : ContinuousOn (fun x : ℝ => clockRootD μ i t x) (Icc (0:ℝ) 1) := by
    have hc : ContinuousOn (fun x : ℝ => (t,x)) (Icc (0:ℝ) 1) :=
      (continuous_const.prodMk continuous_id).continuousOn
    have hh := (clockRootD_cont hd hs i).comp hc (fun x hx => ⟨ht,hx⟩)
    exact hh.congr fun x hx => by simp
  unfold clockAxisJ clockAxisG
  fun_prop

theorem clockAxisJ_intervalIntegrable (hd : 2 ≤ d) (hs : Standard μ)
    (i : Fin d) {t : ℝ} (ht : 0 < t) :
    IntervalIntegrable (clockAxisJ μ i t) volume 0 1 :=
  (clockAxisJ_continuousOn hd hs i ht).intervalIntegrable_of_Icc zero_le_one

private theorem scalePair_v {t : ℝ} (ht : 0 < t) (x : ℝ) :
    (ClockAmp.scale.pair).v t t x = t := by
  simp only [ClockAmp.pair,ClockAmp.left,ClockAmp.right,ClockAmp.scale,ClockJet.mul]
  exact Real.mul_self_sqrt ht.le

private theorem scalePair_l {t : ℝ} (ht : 0 < t) (x : ℝ) :
    (ClockAmp.scale.pair).l t t x = 1/2 := by
  have hroot : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  simp only [ClockAmp.pair,ClockAmp.left,ClockAmp.right,ClockAmp.scale,ClockJet.mul]
  field_simp [hroot]
  ring

private theorem scalePair_r {t : ℝ} (ht : 0 < t) (x : ℝ) :
    (ClockAmp.scale.pair).r t t x = 1/2 := by
  have hroot : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  simp only [ClockAmp.pair,ClockAmp.left,ClockAmp.right,ClockAmp.scale,ClockJet.mul]
  field_simp [hroot]
  ring

private theorem scalePair_m {t : ℝ} (ht : 0 < t) (x : ℝ) :
    (ClockAmp.scale.pair).m t t x = 1/(4*t) := by
  have hroot : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  have hsqrt : (Real.sqrt t)^2 = t := Real.sq_sqrt ht.le
  simp only [ClockAmp.pair,ClockAmp.left,ClockAmp.right,ClockAmp.scale,ClockJet.mul]
  field_simp [hroot]
  nlinarith

private theorem rootPair_v (hd : 2 ≤ d) (hs : Standard μ) {t : ℝ}
    (ht : 0 < t) (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) (j : Fin d) :
    (ClockAmp.root hd hs j).pair.v t t x = prescribed μ (t*x) j := by
  have hM := hs.prescribed_allowed hd (mul_nonneg ht.le hx.1)
  simp only [ClockAmp.pair,ClockAmp.left,ClockAmp.right,ClockAmp.root,
    ClockJet.mul,clockRoot]
  exact Real.mul_self_sqrt (hM.nonneg j)

private theorem rootPair_l (hd : 2 ≤ d) (hs : Standard μ) {t : ℝ}
    (_ht : 0 < t) (x : ℝ) (_hx : x ∈ Icc (0:ℝ) 1) (j : Fin d) :
    (ClockAmp.root hd hs j).pair.l t t x =
      Real.sqrt (prescribed μ (t*x) j) * clockRootD μ j t x := by
  simp only [ClockAmp.pair,ClockAmp.left,ClockAmp.right,ClockAmp.root,
    ClockJet.mul,clockRoot]
  ring

private theorem rootPair_r (hd : 2 ≤ d) (hs : Standard μ) {t : ℝ}
    (_ht : 0 < t) (x : ℝ) (_hx : x ∈ Icc (0:ℝ) 1) (j : Fin d) :
    (ClockAmp.root hd hs j).pair.r t t x =
      Real.sqrt (prescribed μ (t*x) j) * clockRootD μ j t x := by
  simp only [ClockAmp.pair,ClockAmp.left,ClockAmp.right,ClockAmp.root,
    ClockJet.mul,clockRoot]
  ring

private theorem rootPair_m (hd : 2 ≤ d) (hs : Standard μ) {t : ℝ}
    (_ht : 0 < t) (x : ℝ) (_hx : x ∈ Icc (0:ℝ) 1) (j : Fin d) :
    (ClockAmp.root hd hs j).pair.m t t x = (clockRootD μ j t x)^2 := by
  simp only [ClockAmp.pair,ClockAmp.left,ClockAmp.right,ClockAmp.root,
    ClockJet.mul,clockRoot]
  ring

private theorem axisDamp_l (d : ℕ) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    (ClockJet.axisDamp d).l t t x = clockAxisG d := by
  simp only [ClockJet.axisDamp,ClockJet.add,ClockJet.mul,ClockJet.c,
    ClockJet.zeroParam,ClockAmp.idAmp,ClockAmp.left,ClockAmp.right]
  rw [scalePair_l ht x]
  unfold clockAxisG
  ring

private theorem axisDamp_r (d : ℕ) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    (ClockJet.axisDamp d).r t t x = clockAxisG d := by
  simp only [ClockJet.axisDamp,ClockJet.add,ClockJet.mul,ClockJet.c,
    ClockJet.zeroParam,ClockAmp.idAmp,ClockAmp.left,ClockAmp.right]
  rw [scalePair_r ht x]
  unfold clockAxisG
  ring

private theorem axisDamp_m (d : ℕ) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    (ClockJet.axisDamp d).m t t x = 1/(2*order d*t) := by
  simp only [ClockJet.axisDamp,ClockJet.add,ClockJet.mul,ClockJet.c,
    ClockJet.zeroParam,ClockAmp.idAmp,ClockAmp.left,ClockAmp.right]
  rw [scalePair_m ht x]
  ring

private theorem axisForce_v (hd : 2 ≤ d) (hs : Standard μ) {t : ℝ}
    (ht : 0 < t) (i : Fin d) (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    (ClockJet.axisForce hd hs i).v t t x =
      2*t*((d:ℝ)*prescribed μ (t*x) i-∑ j, prescribed μ (t*x) j) := by
  simp only [ClockJet.axisForce,ClockJet.mul,ClockJet.sub,ClockJet.c,
    ClockJet.zeroParam,ClockJet.total,scalePair_v ht x,
    rootPair_v hd hs ht x hx]

private theorem axisForce_l (hd : 2 ≤ d) (hs : Standard μ) {t : ℝ}
    (ht : 0 < t) (i : Fin d) (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    (ClockJet.axisForce hd hs i).l t t x =
      ((d:ℝ)*prescribed μ (t*x) i-∑ j, prescribed μ (t*x) j) +
        2*t*((d:ℝ)*Real.sqrt (prescribed μ (t*x) i)*clockRootD μ i t x-
          ∑ j, Real.sqrt (prescribed μ (t*x) j)*clockRootD μ j t x) := by
  simp only [ClockJet.axisForce,ClockJet.mul,ClockJet.sub,ClockJet.c,
    ClockJet.zeroParam,ClockJet.total,scalePair_v ht x,scalePair_l ht x,
    rootPair_v hd hs ht x hx,rootPair_l hd hs ht x hx]
  ring

private theorem axisForce_r (hd : 2 ≤ d) (hs : Standard μ) {t : ℝ}
    (ht : 0 < t) (i : Fin d) (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    (ClockJet.axisForce hd hs i).r t t x =
      ((d:ℝ)*prescribed μ (t*x) i-∑ j, prescribed μ (t*x) j) +
        2*t*((d:ℝ)*Real.sqrt (prescribed μ (t*x) i)*clockRootD μ i t x-
          ∑ j, Real.sqrt (prescribed μ (t*x) j)*clockRootD μ j t x) := by
  simp only [ClockJet.axisForce,ClockJet.mul,ClockJet.sub,ClockJet.c,
    ClockJet.zeroParam,ClockJet.total,scalePair_v ht x,scalePair_r ht x,
    rootPair_v hd hs ht x hx,rootPair_r hd hs ht x hx]
  ring

private theorem axisForce_m (hd : 2 ≤ d) (hs : Standard μ) {t : ℝ}
    (ht : 0 < t) (i : Fin d) (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    (ClockJet.axisForce hd hs i).m t t x =
      ((d:ℝ)*prescribed μ (t*x) i-∑ j, prescribed μ (t*x) j)/(2*t) +
        2*((d:ℝ)*Real.sqrt (prescribed μ (t*x) i)*clockRootD μ i t x-
          ∑ j, Real.sqrt (prescribed μ (t*x) j)*clockRootD μ j t x) +
        2*t*((d:ℝ)*(clockRootD μ i t x)^2-∑ j, (clockRootD μ j t x)^2) := by
  have hroot : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  simp only [ClockJet.axisForce,ClockJet.mul,ClockJet.sub,ClockJet.c,
    ClockJet.zeroParam,ClockJet.total,scalePair_v ht x,scalePair_l ht x,
    scalePair_r ht x,scalePair_m ht x,rootPair_v hd hs ht x hx,
    rootPair_l hd hs ht x hx,rootPair_r hd hs ht x hx,
    rootPair_m hd hs ht x hx]
  field_simp [hroot]
  ring

private def axisA (μ : Measure (Space d)) (i : Fin d) (t x : ℝ) : ℝ :=
  (d:ℝ)*prescribed μ (t*x) i - ∑ j, prescribed μ (t*x) j

private def axisB (μ : Measure (Space d)) (i : Fin d) (t x : ℝ) : ℝ :=
  (d:ℝ)*Real.sqrt (prescribed μ (t*x) i)*clockRootD μ i t x -
    ∑ j, Real.sqrt (prescribed μ (t*x) j)*clockRootD μ j t x

private def axisC (μ : Measure (Space d)) (i : Fin d) (t x : ℝ) : ℝ :=
  (d:ℝ)*(clockRootD μ i t x)^2 - ∑ j, (clockRootD μ j t x)^2

private theorem axisForce_v_compact (hd : 2 ≤ d) (hs : Standard μ) {t : ℝ}
    (ht : 0 < t) (i : Fin d) (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    (ClockJet.axisForce hd hs i).v t t x = 2*t*axisA μ i t x := by
  rw [axisForce_v hd hs ht i x hx]
  rfl

private theorem axisForce_l_compact (hd : 2 ≤ d) (hs : Standard μ) {t : ℝ}
    (ht : 0 < t) (i : Fin d) (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    (ClockJet.axisForce hd hs i).l t t x = axisA μ i t x + 2*t*axisB μ i t x := by
  rw [axisForce_l hd hs ht i x hx]
  unfold axisA axisB
  ring

private theorem axisForce_r_compact (hd : 2 ≤ d) (hs : Standard μ) {t : ℝ}
    (ht : 0 < t) (i : Fin d) (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    (ClockJet.axisForce hd hs i).r t t x = axisA μ i t x + 2*t*axisB μ i t x := by
  rw [axisForce_r hd hs ht i x hx]
  unfold axisA axisB
  ring

private theorem axisForce_m_compact (hd : 2 ≤ d) (hs : Standard μ) {t : ℝ}
    (ht : 0 < t) (i : Fin d) (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    (ClockJet.axisForce hd hs i).m t t x =
      axisA μ i t x/(2*t) + 2*axisB μ i t x + 2*t*axisC μ i t x := by
  rw [axisForce_m hd hs ht i x hx]
  unfold axisA axisB axisC
  ring

private theorem clockAxisJ_expanded (hd : 2 ≤ d) (hs : Standard μ) {t : ℝ}
    (ht : 0 < t) (j : Fin d) (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    clockAxisJ μ j t x =
      2*Real.exp (2*clockAxisG d*t*(x-1)) *
        ((1/(4*t) + clockAxisG d*(x-1) + clockAxisG d^2*(x-1)^2*t +
              (x-1)/(2*order d))*prescribed μ (t*x) j +
          (1+2*clockAxisG d*(x-1)*t)*
              (Real.sqrt (prescribed μ (t*x) j)*clockRootD μ j t x) +
          t*(clockRootD μ j t x)^2) := by
  have hq : order d ≠ 0 := (order_pos hd).ne'
  have hroot : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hM : 0 ≤ prescribed μ (t*x) j :=
    (hs.prescribed_allowed hd (mul_nonneg ht.le hx.1)).nonneg j
  have hMsqrt := Real.sq_sqrt hM
  have htsqrt := Real.sq_sqrt ht.le
  generalize _hgen : Real.sqrt t = z at htsqrt hroot hM hMsqrt ⊢
  rw [← htsqrt] at hM hMsqrt ⊢
  unfold clockAxisJ
  ring_nf
  simp_rw [Real.sqrt_sq hroot.le]
  simp_rw [hMsqrt]
  field_simp [hroot.ne',hq]
  ring

private theorem axis_force_expansion {q t g y A B C : ℝ}
    (hq : q ≠ 0) (ht : t ≠ 0) :
    A/(2*t) + 2*B + 2*t*C + g*y*(2*A+4*t*B) +
        (g^2*y^2+y/(2*q*t))*(2*t*A) =
      2*((1/(4*t)+g*y+g^2*y^2*t+y/(2*q))*A +
        (1+2*g*y*t)*B+t*C) := by
  field_simp [hq,ht]
  ring

private theorem clockAxisJ_difference (hd : 2 ≤ d) (hs : Standard μ)
    {t : ℝ} (ht : 0 < t) (i : Fin d) (x : ℝ)
    (hx : x ∈ Icc (0:ℝ) 1) :
    (d:ℝ)*clockAxisJ μ i t x - ∑ j, clockAxisJ μ j t x =
      2*Real.exp (2*clockAxisG d*t*(x-1)) *
        ((1/(4*t)+clockAxisG d*(x-1)+clockAxisG d^2*(x-1)^2*t+
            (x-1)/(2*order d))*axisA μ i t x +
          (1+2*clockAxisG d*(x-1)*t)*axisB μ i t x +
          t*axisC μ i t x) := by
  have hj (j : Fin d) := clockAxisJ_expanded hd hs ht j x hx
  have hsum : (∑ j, clockAxisJ μ j t x) =
      2*Real.exp (2*clockAxisG d*t*(x-1)) *
        ((1/(4*t)+clockAxisG d*(x-1)+clockAxisG d^2*(x-1)^2*t+
            (x-1)/(2*order d))*∑ j, prescribed μ (t*x) j +
          (1+2*clockAxisG d*(x-1)*t)*
            ∑ j, Real.sqrt (prescribed μ (t*x) j)*clockRootD μ j t x +
          t*∑ j, (clockRootD μ j t x)^2) := by
    calc
      (∑ j, clockAxisJ μ j t x) =
          ∑ j, 2*Real.exp (2*clockAxisG d*t*(x-1)) *
            ((1/(4*t)+clockAxisG d*(x-1)+clockAxisG d^2*(x-1)^2*t+
                (x-1)/(2*order d))*prescribed μ (t*x) j +
              (1+2*clockAxisG d*(x-1)*t)*
                (Real.sqrt (prescribed μ (t*x) j)*clockRootD μ j t x) +
              t*(clockRootD μ j t x)^2) := by
            apply Finset.sum_congr rfl
            intro j hj'
            exact hj j
      _ = _ := by
        rw [← Finset.mul_sum]
        congr 1
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [hj i,hsum]
  unfold axisA axisB axisC
  ring

private theorem clockAxisRate_diag (d : ℕ) {t : ℝ} (ht : 0 < t) :
    clockAxisRate d t t = 2 * (2 + (order d)⁻¹) * t := by
  unfold clockAxisRate
  rw [Real.mul_self_sqrt ht.le]
  ring

private theorem axis_exp_source {q t g y A B C E : ℝ}
    (hq : q ≠ 0) (ht : t ≠ 0) :
    E*g*y*g*y*(2*t*A) + E*(y/(2*q*t))*(2*t*A) +
      E*g*y*(A+2*t*B) + E*g*y*(A+2*t*B) +
      E*(A/(2*t)+2*B+2*t*C) =
    2*E*((1/(4*t)+g*y+g^2*y^2*t+y/(2*q))*A +
      (1+2*g*y*t)*B+t*C) := by
  field_simp [hq,ht]
  ring

private theorem clockAxisFull_m_compact (hd : 2 ≤ d) (hs : Standard μ)
    {t : ℝ} (ht : 0 < t) (i : Fin d) (x : ℝ)
    (hx : x ∈ Icc (0:ℝ) 1) :
    (ClockJet.axisFull hd hs i).m t t x =
      Real.exp (-clockAxisRate d t t) *
          (clockAxisG d^2-1/(2*order d*t))*((d:ℝ)*diagonal μ i-d) +
        2*Real.exp (clockAxisRate d t t*(x-1)) *
          ((1/(4*t)+clockAxisG d*(x-1)+clockAxisG d^2*(x-1)^2*t+
              (x-1)/(2*order d))*axisA μ i t x +
            (1+2*clockAxisG d*(x-1)*t)*axisB μ i t x +
            t*axisC μ i t x) := by
  have hq : order d ≠ 0 := (order_pos hd).ne'
  have houter :
      (Real.exp (clockAxisRate d t t * (-1)) * (clockAxisG d * (-1)) *
          (clockAxisG d * (-1)) +
        Real.exp (clockAxisRate d t t * (-1)) * ((1/(2*order d*t)) * (-1))) *
          ((d:ℝ)*diagonal μ i-d) =
      Real.exp (-clockAxisRate d t t) *
        (clockAxisG d^2-1/(2*order d*t))*((d:ℝ)*diagonal μ i-d) := by
    ring
  have hsource := axis_exp_source (q := order d) (t := t) (g := clockAxisG d)
    (y := x-1) (A := axisA μ i t x) (B := axisB μ i t x)
    (C := axisC μ i t x) (E := Real.exp (clockAxisRate d t t*(x-1)))
    hq ht.ne'
  simp only [ClockJet.axisFull,ClockJet.add,ClockJet.mul,ClockJet.exp,
    ClockJet.c,ClockJet.zeroParam]
  simp_rw [ClockJet.axisDamp_v,axisDamp_l d ht x,axisDamp_r d ht x,
    axisDamp_m d ht x,axisForce_v_compact hd hs ht i x hx,
    axisForce_l_compact hd hs ht i x hx,axisForce_r_compact hd hs ht i x hx,
    axisForce_m_compact hd hs ht i x hx]
  simp only [mul_zero,add_zero]
  rw [houter]
  linear_combination hsource

theorem clockAxisFull_m (hd : 2 ≤ d) (hs : Standard μ) {t : ℝ} (ht : 0 < t)
    (i : Fin d) (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    (ClockJet.axisFull hd hs i).m t t x =
      Real.exp (-2*clockAxisG d*t) *
          (clockAxisG d^2 - 1/(2*order d*t)) * ((d:ℝ)*diagonal μ i-d) +
        ((d:ℝ)*clockAxisJ μ i t x - ∑ j, clockAxisJ μ j t x) := by
  have hrate : clockAxisRate d t t = 2*clockAxisG d*t := by
    simpa [clockAxisG] using clockAxisRate_diag d ht
  have hE₀ : Real.exp (-clockAxisRate d t t) = Real.exp (-2*clockAxisG d*t) := by
    apply Real.exp_injective
    rw [hrate]
    ring
  have hE₁ : Real.exp (clockAxisRate d t t*(x-1)) =
      Real.exp (2*clockAxisG d*t*(x-1)) := by
    apply Real.exp_injective
    rw [hrate]
  rw [clockAxisFull_m_compact hd hs ht i x hx,hE₀,hE₁,
    clockAxisJ_difference hd hs ht i x hx]

theorem clockCoordSpeed_explicit (hd : 2 ≤ d) (hs : Standard μ)
    (i : Fin d) {t : ℝ} (ht : 0 < t) :
    clockCoordSpeed hd hs i t =
      clockSpeedSq μ t / (d:ℝ) +
        Real.exp (-2*clockAxisG d*t) *
          (clockAxisG d^2 - 1/(2*order d*t)) * (diagonal μ i-1) +
        ∫ x in (0:ℝ)..1,
          clockAxisJ μ i t x - (∑ j, clockAxisJ μ j t x)/(d:ℝ) := by
  let C := Real.exp (-2*clockAxisG d*t) *
    (clockAxisG d^2 - 1/(2*order d*t))
  let R := fun x : ℝ =>
    (d:ℝ)*clockAxisJ μ i t x - ∑ j, clockAxisJ μ j t x
  have hJcont (j : Fin d) :
      ContinuousOn (clockAxisJ μ j t) (Icc (0:ℝ) 1) :=
    clockAxisJ_continuousOn hd hs j ht
  have hsumCont : ContinuousOn
      (fun x : ℝ => ∑ j, clockAxisJ μ j t x) (Icc (0:ℝ) 1) :=
    continuousOn_finsetSum _ fun j _ => hJcont j
  have hrestCont : ContinuousOn R (Icc (0:ℝ) 1) := by
    have hfirst : ContinuousOn
        (fun x : ℝ => (d:ℝ)*clockAxisJ μ i t x) (Icc (0:ℝ) 1) :=
      continuousOn_const.mul (hJcont i)
    exact hfirst.sub hsumCont
  have hrest : IntervalIntegrable R volume 0 1 :=
    hrestCont.intervalIntegrable_of_Icc zero_le_one
  have hAxis : clockAxisSpeed hd hs i t =
      C*((d:ℝ)*diagonal μ i-d) + ∫ x in (0:ℝ)..1, R x := by
    calc
      clockAxisSpeed hd hs i t =
          ∫ x in (0:ℝ)..1, C*((d:ℝ)*diagonal μ i-d) + R x := by
        unfold clockAxisSpeed
        apply intervalIntegral.integral_congr
        rw [Set.uIcc_of_le zero_le_one]
        intro x hx
        simpa only [C,R] using clockAxisFull_m hd hs ht i x hx
      _ = C*((d:ℝ)*diagonal μ i-d) + ∫ x in (0:ℝ)..1, R x := by
        rw [intervalIntegral.integral_add intervalIntegrable_const hrest,
          intervalIntegral.integral_const]
        simp
  have hdpos : 0 < d := lt_of_lt_of_le (by norm_num) hd
  have hd0 : (d:ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hdpos)
  have hscale : (∫ x in (0:ℝ)..1, R x)/(d:ℝ) =
      ∫ x in (0:ℝ)..1,
        clockAxisJ μ i t x - (∑ j, clockAxisJ μ j t x)/(d:ℝ) := by
    rw [← intervalIntegral.integral_div]
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le zero_le_one]
    intro x hx
    dsimp [R]
    field_simp [hd0]
  unfold clockCoordSpeed
  rw [hAxis]
  calc
    ((C*((d:ℝ)*diagonal μ i-d) + ∫ x in (0:ℝ)..1, R x) +
        clockSpeedSq μ t)/(d:ℝ) =
        clockSpeedSq μ t/(d:ℝ) + C*(diagonal μ i-1) +
          (∫ x in (0:ℝ)..1, R x)/(d:ℝ) := by
      field_simp [hd0]
      ring
    _ = clockSpeedSq μ t/(d:ℝ) + C*(diagonal μ i-1) +
          ∫ x in (0:ℝ)..1,
            clockAxisJ μ i t x - (∑ j, clockAxisJ μ j t x)/(d:ℝ) := by
      rw [hscale]

#print axioms clockAxisJ_intervalIntegrable
#print axioms clockAxisFull_m
#print axioms clockCoordSpeed_explicit

end
end Landau.Sharp
