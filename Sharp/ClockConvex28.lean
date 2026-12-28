module
public import Sharp.AxisExplicit
public import Sharp.ClockSpread
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000

variable {d : ℕ} {μ ρ η : Measure (Space d)} {t a x : ℝ}

def clockConvexLinearSource (d : ℕ) (μ : Measure (Space d))
    (j : Fin d) (t x : ℝ) : ℝ :=
  let g := clockAxisG d
  let ac := 1/(4*t)+g*(x-1)+g^2*(x-1)^2*t+(x-1)/(2*order d)
  let bc := 1+2*g*(x-1)*t
  ac*prescribed μ (t*x) j + bc*(relaxationRate d*x/2*(1-prescribed μ (t*x) j))

def clockConvexAffineIntegrand (d : ℕ) (μ : Measure (Space d))
    (i : Fin d) (t x : ℝ) : ℝ :=
  Real.exp (2*t*(x-1))/t +
    2*Real.exp (2*clockAxisG d*t*(x-1)) *
      (clockConvexLinearSource d μ i t x -
        (∑ j, clockConvexLinearSource d μ j t x)/(d:ℝ))

def clockConvexNonlinearIntegrand (d : ℕ) (μ : Measure (Space d))
    (i : Fin d) (t x : ℝ) : ℝ :=
  let g := clockAxisG d
  2*t*((Real.exp (2*g*t*(x-1)))*(clockRootD μ i t x)^2 +
    (Real.exp (2*t*(x-1))-Real.exp (2*g*t*(x-1)))/(d:ℝ) *
      ∑ j, (clockRootD μ j t x)^2)

def clockConvexNonlinear (d : ℕ) (μ : Measure (Space d))
    (i : Fin d) (t : ℝ) :=
  ∫ x in (0:ℝ)..1, clockConvexNonlinearIntegrand d μ i t x

def clockConvexAffinePart (d : ℕ) (μ : Measure (Space d))
    (t : ℝ) (i : Fin d) (A : ℝ) :=
  Real.exp (-2*clockAxisG d*t)*(clockAxisG d^2-1/(2*order d*t))*
      (diagonal μ i-1) +
    (∫ x in (0:ℝ)..1, clockConvexAffineIntegrand d μ i t x) -
    4*Real.exp (-2*t)^2*diagonal μ i -
    2*A*clockVarHalf μ t i+A^2*clockVar μ t i

private theorem clockAxisJ_expanded_local (hd : 2 ≤ d) (hs : Standard μ) {t : ℝ}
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

private theorem clockRootD_cross (hd : 2 ≤ d) (hs : Standard μ) {t : ℝ}
    (ht : 0 < t) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (j : Fin d) :
    Real.sqrt (prescribed μ (t*x) j)*clockRootD μ j t x =
      relaxationRate d*x/2*(1-prescribed μ (t*x) j) := by
  by_cases hx0 : x = 0
  · subst x
    simp [clockRootD,clockRoot,prescribed]
  have hxp : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
  have hp : 0 < prescribed μ (t*x) j := prescribed_strict hd hs (mul_pos ht hxp) j
  have hrate : driftRate (prescribed μ (t*x)) (order d) j =
      relaxationRate d*(1-prescribed μ (t*x) j) := by
    unfold driftRate relaxationRate
    ring
  unfold clockRootD clockRoot
  rw [hrate]
  field_simp [Real.sqrt_ne_zero'.mpr hp]

private theorem clockAxisJ_decomp (hd : 2 ≤ d) (hs : Standard μ) {t : ℝ}
    (ht : 0 < t) (j : Fin d) (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    clockAxisJ μ j t x =
      2*Real.exp (2*clockAxisG d*t*(x-1)) *
        ((1/(4*t)+clockAxisG d*(x-1)+clockAxisG d^2*(x-1)^2*t+
            (x-1)/(2*order d))*prescribed μ (t*x) j+
          (1+2*clockAxisG d*(x-1)*t)*
            (relaxationRate d*x/2*(1-prescribed μ (t*x) j))+
          t*(clockRootD μ j t x)^2) := by
  rw [clockAxisJ_expanded_local hd hs ht j x hx,
    clockRootD_cross hd hs ht hx j]

private theorem clockRootD_cont_x (hd : 2 ≤ d) (hs : Standard μ) {t : ℝ}
    (ht : 0 < t) (j : Fin d) :
    ContinuousOn (fun x : ℝ => clockRootD μ j t x) (Icc (0:ℝ) 1) := by
  have hc : ContinuousOn (fun x : ℝ => (t,x)) (Icc (0:ℝ) 1) :=
    (continuous_const.prodMk continuous_id).continuousOn
  have hh := (clockRootD_cont hd hs j).comp hc (fun x hx => ⟨ht,hx⟩)
  exact hh.congr fun x hx => by simp

private theorem clockConvexAffineIntegrand_int (hd : 2 ≤ d)
    {t : ℝ} (ht : 0 < t) (i : Fin d) :
    IntervalIntegrable (clockConvexAffineIntegrand d μ i t) volume 0 1 := by
  have hp (j : Fin d) : Continuous (fun x : ℝ => prescribed μ (t*x) j) :=
    (prescribed_cont μ j).comp (continuous_const.mul continuous_id)
  have hq : (d:ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt (lt_of_lt_of_le (by norm_num) hd))
  have htne : t ≠ 0 := ht.ne'
  have hc : ContinuousOn (clockConvexAffineIntegrand d μ i t) (Icc (0:ℝ) 1) := by
    unfold clockConvexAffineIntegrand clockConvexLinearSource
    fun_prop
  exact hc.intervalIntegrable_of_Icc zero_le_one

private theorem clockConvexNonlinearIntegrand_int (hd : 2 ≤ d) (hs : Standard μ)
    {t : ℝ} (ht : 0 < t) (i : Fin d) :
    IntervalIntegrable (clockConvexNonlinearIntegrand d μ i t) volume 0 1 := by
  have hr (j : Fin d) :
      ContinuousOn (fun x : ℝ => clockRootD μ j t x) (Icc (0:ℝ) 1) :=
    clockRootD_cont_x hd hs ht j
  have hc : ContinuousOn (clockConvexNonlinearIntegrand d μ i t) (Icc (0:ℝ) 1) := by
    unfold clockConvexNonlinearIntegrand
    fun_prop
  exact hc.intervalIntegrable_of_Icc zero_le_one

private theorem clockConvexLinearSource_sum (hd : 2 ≤ d) (hs : Standard μ)
    {t x : ℝ} (ht : 0 < t) (hx : x ∈ Icc (0:ℝ) 1) :
    ∑ j, clockConvexLinearSource d μ j t x =
      (1/(4*t)+clockAxisG d*(x-1)+clockAxisG d^2*(x-1)^2*t+
        (x-1)/(2*order d))*(d:ℝ) := by
  let ac := 1/(4*t)+clockAxisG d*(x-1)+clockAxisG d^2*(x-1)^2*t+
      (x-1)/(2*order d)
  let bc := 1+2*clockAxisG d*(x-1)*t
  have hP : ∑ j, prescribed μ (t*x) j = (d:ℝ) :=
    (hs.prescribed_allowed hd (mul_nonneg ht.le hx.1)).trace
  have hN : ∑ j, (1-prescribed μ (t*x) j) = 0 := by
    rw [Finset.sum_sub_distrib]
    simp [hP]
  have hS :
      ∑ j, (ac*prescribed μ (t*x) j+
          bc*(relaxationRate d*x/2*(1-prescribed μ (t*x) j))) = ac*(d:ℝ) := by
    calc
      ∑ j, (ac*prescribed μ (t*x) j+
          bc*(relaxationRate d*x/2*(1-prescribed μ (t*x) j))) =
          ac*(∑ j, prescribed μ (t*x) j)+
            (bc*(relaxationRate d*x/2))*(∑ j, (1-prescribed μ (t*x) j)) := by
        rw [Finset.sum_add_distrib]
        rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
        congr 1; ring
      _ = ac*(d:ℝ) := by rw [hP,hN];ring
  simpa [clockConvexLinearSource,ac,bc] using hS
private theorem clockConvex_integrand_identity (hd : 2 ≤ d) (hs : Standard μ)
    {t : ℝ} (ht : 0 < t) (i : Fin d) (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    clockEnergy μ t x/(d:ℝ) +
        (clockAxisJ μ i t x-(∑ j, clockAxisJ μ j t x)/(d:ℝ)) =
      clockConvexAffineIntegrand d μ i t x+
        clockConvexNonlinearIntegrand d μ i t x := by
  have hj (j : Fin d) := clockAxisJ_decomp hd hs ht j x hx
  let g := clockAxisG d
  let ac := 1/(4*t)+g*(x-1)+g^2*(x-1)^2*t+(x-1)/(2*order d)
  let bc := 1+2*g*(x-1)*t
  let L := fun j : Fin d => ac*prescribed μ (t*x) j+
    bc*(relaxationRate d*x/2*(1-prescribed μ (t*x) j))
  let S := Finset.univ.sum L
  let R := Finset.univ.sum (fun j : Fin d => (clockRootD μ j t x)^2)
  have hsum : ∑ j, clockAxisJ μ j t x =
      2*Real.exp (2*g*t*(x-1))*(S+t*R) := by
    calc
      ∑ j, clockAxisJ μ j t x =
          ∑ j, 2*Real.exp (2*g*t*(x-1))*(L j+t*(clockRootD μ j t x)^2) := by
            apply Finset.sum_congr rfl
            intro j hj'
            simpa [g,ac,bc,L] using hj j
      _ = _ := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hd0 : (d:ℝ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (lt_of_lt_of_le (by norm_num) hd))
  have hsource : S = ac*(d:ℝ) := by
    have h := clockConvexLinearSource_sum hd hs ht hx
    simpa [S,L,clockConvexLinearSource,g,ac,bc] using h
  have heG : 2*clockAxisG d*t*(x-1) = t*x*clockAxisG d*2-t*clockAxisG d*2 := by ring
  have heT : 2*t*(x-1) = -(t*2)+t*x*2 := by ring
  rw [hsource,heG] at hsum
  rw [clockEnergy]
  rw [hj i, hsum]
  simp_rw [heG,heT]
  unfold clockConvexAffineIntegrand clockConvexNonlinearIntegrand
  have hLi (j : Fin d) : clockConvexLinearSource d μ j t x = L j := by
    simp [clockConvexLinearSource,L,ac,bc,g]
  rw [hLi i]
  have hsourceI :
      ∑ j, clockConvexLinearSource d μ j t x = ac*(d:ℝ) := by
    have h := clockConvexLinearSource_sum hd hs ht hx
    simpa [g,ac] using h
  rw [hsourceI]
  dsimp [L,ac,bc,g,R] at *
  field_simp [hd0]; ring_nf
theorem clockResidual_eq_convexParts (hd : 2 ≤ d) (hs : Standard μ)
    (ht : 0 < t) (i : Fin d) (A : ℝ) :
    clockResidual hd hs t i A =
      clockConvexAffinePart d μ t i A + clockConvexNonlinear d μ i t := by
  have hJc (j : Fin d) : ContinuousOn (clockAxisJ μ j t) (Icc (0:ℝ) 1) :=
    clockAxisJ_continuousOn hd hs j ht
  have hsumc : ContinuousOn (fun x : ℝ => ∑ j, clockAxisJ μ j t x)
      (Icc (0:ℝ) 1) := continuousOn_finsetSum _ fun j _ => hJc j
  have hJint :
      IntervalIntegrable
        (fun x : ℝ => clockAxisJ μ i t x-
          (∑ j,clockAxisJ μ j t x)/(d:ℝ)) volume 0 1 :=
    ((hJc i).intervalIntegrable_of_Icc zero_le_one).sub
      ((hsumc.div_const (d:ℝ)).intervalIntegrable_of_Icc zero_le_one)
  have hEint := clockEnergy_int hd hs ht
  have hAint := clockConvexAffineIntegrand_int (μ:=μ) hd ht i
  have hNint := clockConvexNonlinearIntegrand_int hd hs ht i
  have hparts :
      (∫ x in (0:ℝ)..1,
          clockEnergy μ t x/(d:ℝ) +
            (clockAxisJ μ i t x-(∑ j,clockAxisJ μ j t x)/(d:ℝ))) =
        (∫ x in (0:ℝ)..1, clockConvexAffineIntegrand d μ i t x) +
          (∫ x in (0:ℝ)..1, clockConvexNonlinearIntegrand d μ i t x) := by
    calc
      _ = ∫ x in (0:ℝ)..1,
          clockConvexAffineIntegrand d μ i t x+
            clockConvexNonlinearIntegrand d μ i t x := by
        apply intervalIntegral.integral_congr
        rw [Set.uIcc_of_le zero_le_one]
        intro x hx
        exact clockConvex_integrand_identity hd hs ht i x hx
      _ = _ := intervalIntegral.integral_add hAint hNint
  have hsplit :
      clockSpeedSq μ t/(d:ℝ) +
        (∫ x in (0:ℝ)..1,
          clockAxisJ μ i t x-(∑ j,clockAxisJ μ j t x)/(d:ℝ)) =
      ∫ x in (0:ℝ)..1,
        clockEnergy μ t x/(d:ℝ)+
          (clockAxisJ μ i t x-(∑ j,clockAxisJ μ j t x)/(d:ℝ)) := by
    calc
      _ = (∫ x in (0:ℝ)..1,clockEnergy μ t x)/(d:ℝ) +
          (∫ x in (0:ℝ)..1,
            clockAxisJ μ i t x-(∑ j,clockAxisJ μ j t x)/(d:ℝ)) := by
        rfl
      _ = _ := by
        rw [← intervalIntegral.integral_div]
        rw [intervalIntegral.integral_add (hEint.div_const _) hJint]
  have hcoord := clockCoordSpeed_explicit hd hs i ht
  have hcoord' :
      clockCoordSpeed hd hs i t =
        (∫ x in (0:ℝ)..1,
          clockEnergy μ t x/(d:ℝ)+
            (clockAxisJ μ i t x-(∑ j,clockAxisJ μ j t x)/(d:ℝ)))+
          Real.exp (-2*clockAxisG d*t)*(clockAxisG d^2-1/(2*order d*t))*
            (diagonal μ i-1) := by
    rw [hcoord]
    calc
      _ = (clockSpeedSq μ t/(d:ℝ)+
          (∫ x in (0:ℝ)..1,
            clockAxisJ μ i t x-(∑ j,clockAxisJ μ j t x)/(d:ℝ)))+
          Real.exp (-2*clockAxisG d*t)*(clockAxisG d^2-1/(2*order d*t))*
            (diagonal μ i-1) := by ring
      _ = _ := by rw [hsplit]
  unfold clockResidual
  rw [hcoord',hparts]
  unfold clockConvexAffinePart clockConvexNonlinear
  ring
private theorem reciprocal_mix_convex (p q a : ℝ) (hp : 0 < p) (hq : 0 < q)
    (ha : 0 ≤ a) (ha' : a ≤ 1) :
    1 / ((1-a)*p+a*q) ≤ (1-a)/p+a/q := by
  have h1a : 0 ≤ 1-a := sub_nonneg.mpr ha'
  have hm : 0 < (1-a)*p+a*q := by
    by_cases ha0 : a = 0
    · simpa [ha0] using hp
    by_cases ha1eq : a = 1
    · simpa [ha1eq] using hq
    have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have halt : a < 1 := lt_of_le_of_ne ha' ha1eq
    have h1apos : 0 < 1-a := sub_pos.mpr halt
    positivity
  have hprod : 1 ≤ ((1-a)*p+a*q)*((1-a)/p+a/q) := by
    field_simp [hp.ne',hq.ne']
    nlinarith [mul_nonneg (mul_nonneg ha (sub_nonneg.mpr ha'))
      (sq_nonneg (p-q))]
  exact (div_le_iff₀ hm).2 (by simpa [mul_comm] using hprod)

private theorem rootDsq_mix_convex (p q a : ℝ) (hp : 0 < p) (hq : 0 < q)
    (ha : 0 ≤ a) (ha' : a ≤ 1) :
    (1-((1-a)*p+a*q))^2/((1-a)*p+a*q) ≤
      (1-a)*((1-p)^2/p)+a*((1-q)^2/q) := by
  have h1a : 0 ≤ 1-a := sub_nonneg.mpr ha'
  have hm : 0 < (1-a)*p+a*q := by
    by_cases ha0 : a = 0
    · simpa [ha0] using hp
    by_cases ha1eq : a = 1
    · simpa [ha1eq] using hq
    have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have halt : a < 1 := lt_of_le_of_ne ha' ha1eq
    have h1apos : 0 < 1-a := sub_pos.mpr halt
    positivity
  have hr := reciprocal_mix_convex p q a hp hq ha ha'
  have hId (x : ℝ) (hx : x ≠ 0) : (1-x)^2/x = 1/x-2+x := by
    field_simp
    ring
  rw [hId _ hm.ne', hId _ hp.ne', hId _ hq.ne']
  have hcancel : (1-a)*(1/p-2+p)+a*(1/q-2+q) -
      (1/((1-a)*p+a*q)-2+((1-a)*p+a*q)) =
      ((1-a)/p+a/q)-1/((1-a)*p+a*q) := by ring
  linarith [hr]

theorem prescribed_mix (hdiag : ∀ j : Fin d,
    diagonal μ j = (1-a)*diagonal ρ j+a*diagonal η j) (x : ℝ) (j : Fin d) :
    prescribed μ (t*x) j = (1-a)*prescribed ρ (t*x) j+a*prescribed η (t*x) j := by
  unfold prescribed diffusivity
  rw [hdiag j]
  ring

theorem clockRootD_square_mix (hd : 2 ≤ d) (hsμ : Standard μ)
    (hsρ : Standard ρ) (hsη : Standard η)
    (hdiag : ∀ j : Fin d,
      diagonal μ j = (1-a)*diagonal ρ j+a*diagonal η j)
    (ht : 0 < t) (hx : 0 < x) (j : Fin d)
    (ha : 0 ≤ a) (ha' : a ≤ 1) :
    (clockRootD μ j t x)^2 ≤
      (1-a)*(clockRootD ρ j t x)^2+a*(clockRootD η j t x)^2 := by
  have hpm : prescribed μ (t*x) j =
      (1-a)*prescribed ρ (t*x) j+a*prescribed η (t*x) j := prescribed_mix hdiag x j
  have hμp : 0 < prescribed μ (t*x) j := prescribed_strict hd hsμ (mul_pos ht hx) j
  have hρp : 0 < prescribed ρ (t*x) j := prescribed_strict hd hsρ (mul_pos ht hx) j
  have hηp : 0 < prescribed η (t*x) j := prescribed_strict hd hsη (mul_pos ht hx) j
  rw [clockRootD_square hd hsμ ht hx j, clockRootD_square hd hsρ ht hx j,
    clockRootD_square hd hsη ht hx j, hpm]
  have hscalar := rootDsq_mix_convex _ _ _ hρp hηp ha ha'
  have hc : 0 ≤ (relaxationRate d*x)^2/4 := by positivity
  have hmul := mul_le_mul_of_nonneg_left hscalar hc
  calc
    (relaxationRate d*x)^2/4 *
        ((1-((1-a)*prescribed ρ (t*x) j+a*prescribed η (t*x) j))^2 /
          ((1-a)*prescribed ρ (t*x) j+a*prescribed η (t*x) j)) ≤
        (relaxationRate d*x)^2/4 *
          ((1-a)*((1-prescribed ρ (t*x) j)^2/prescribed ρ (t*x) j)+
            a*((1-prescribed η (t*x) j)^2/prescribed η (t*x) j)) := hmul
    _ = _ := by ring_nf

private theorem clockConvexLinearSource_mix
    (hdiag : ∀ j : Fin d,
      diagonal μ j = (1-a)*diagonal ρ j+a*diagonal η j)
    (x : ℝ) (j : Fin d) :
    clockConvexLinearSource d μ j t x =
      (1-a)*clockConvexLinearSource d ρ j t x+
        a*clockConvexLinearSource d η j t x := by
  unfold clockConvexLinearSource
  simp_rw [prescribed_mix hdiag x]
  ring

private theorem clockConvexAffineIntegrand_mix
    (hdiag : ∀ j : Fin d,
      diagonal μ j = (1-a)*diagonal ρ j+a*diagonal η j)
    (i : Fin d) (x : ℝ) :
    clockConvexAffineIntegrand d μ i t x =
      (1-a)*clockConvexAffineIntegrand d ρ i t x+
        a*clockConvexAffineIntegrand d η i t x := by
  have hi := clockConvexLinearSource_mix (t:=t) (μ:=μ) (ρ:=ρ) (η:=η) (a:=a) hdiag x i
  have hsum :
      (∑ j,clockConvexLinearSource d μ j t x) =
        (1-a)*(∑ j,clockConvexLinearSource d ρ j t x)+
          a*(∑ j,clockConvexLinearSource d η j t x) := by
    calc
      ∑ j,clockConvexLinearSource d μ j t x =
          ∑ j,((1-a)*clockConvexLinearSource d ρ j t x+
            a*clockConvexLinearSource d η j t x) := by
        apply Finset.sum_congr rfl
        intro j hj
        exact clockConvexLinearSource_mix (t:=t) (μ:=μ) (ρ:=ρ) (η:=η) (a:=a) hdiag x j
      _ = _ := by rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
  unfold clockConvexAffineIntegrand
  rw [hi,hsum]
  ring

theorem clockConvexAffinePart_mix (hd : 2 ≤ d) (i : Fin d) (A : ℝ)

    (ht : 0 < t)
    (hdiag : ∀ j : Fin d,
      diagonal μ j = (1-a)*diagonal ρ j+a*diagonal η j) :
    clockConvexAffinePart d μ t i A =
      (1-a)*clockConvexAffinePart d ρ t i A+
        a*clockConvexAffinePart d η t i A := by
  have htemp :
      clockTemp μ t i=(1-a)*clockTemp ρ t i+a*clockTemp η t i := by
    unfold clockTemp
    rw [hdiag i]
    ring
  have hhalf :
      clockVarHalf μ t i=(1-a)*clockVarHalf ρ t i+a*clockVarHalf η t i := by
    unfold clockVarHalf
    rw [htemp,hdiag i]
    ring
  have hvar :
      clockVar μ t i=(1-a)*clockVar ρ t i+a*clockVar η t i := by
    unfold clockVar
    rw [htemp,hdiag i]
    ring
  have hμint := clockConvexAffineIntegrand_int (μ:=μ) hd ht i
  have hρint := clockConvexAffineIntegrand_int (μ:=ρ) hd ht i
  have hηint := clockConvexAffineIntegrand_int (μ:=η) hd ht i
  have hintegral :
      (∫ x in (0:ℝ)..1,clockConvexAffineIntegrand d μ i t x) =
        (1-a)*(∫ x in (0:ℝ)..1,clockConvexAffineIntegrand d ρ i t x)+
          a*(∫ x in (0:ℝ)..1,clockConvexAffineIntegrand d η i t x) := by
    calc
      _ = ∫ x in (0:ℝ)..1,
          (1-a)*clockConvexAffineIntegrand d ρ i t x+
            a*clockConvexAffineIntegrand d η i t x := by
        apply intervalIntegral.integral_congr
        rw [Set.uIcc_of_le zero_le_one]
        intro x hx
        exact clockConvexAffineIntegrand_mix
          (μ:=μ) (ρ:=ρ) (η:=η) (a:=a) hdiag i x
      _ = _ := by
        rw [intervalIntegral.integral_add
          (hρint.const_mul (1-a)) (hηint.const_mul a)]
        rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  unfold clockConvexAffinePart
  rw [hintegral,hdiag i,hhalf,hvar]
  ring
private theorem clockConvexNonlinearIntegrand_mix
    (hd : 2 ≤ d) (hsμ : Standard μ) (hsρ : Standard ρ) (hsη : Standard η)
    (ht : 0 < t)
    (hdiag : ∀ j : Fin d,
      diagonal μ j = (1-a)*diagonal ρ j+a*diagonal η j)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (i : Fin d) (x : ℝ)
    (hx : x ∈ Icc (0:ℝ) 1) :
    clockConvexNonlinearIntegrand d μ i t x ≤
      (1-a)*clockConvexNonlinearIntegrand d ρ i t x+
        a*clockConvexNonlinearIntegrand d η i t x := by
  by_cases hx0 : x=0
  · subst x
    simp [clockConvexNonlinearIntegrand,clockRootD,clockRoot]
  have hxpos : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
  have hroot (j : Fin d) :
      (clockRootD μ j t x)^2 ≤
        (1-a)*(clockRootD ρ j t x)^2+a*(clockRootD η j t x)^2 :=
    clockRootD_square_mix hd hsμ hsρ hsη hdiag ht hxpos j ha ha'
  have hsum :
      (∑ j,(clockRootD μ j t x)^2) ≤
        (1-a)*(∑ j,(clockRootD ρ j t x)^2)+
          a*(∑ j,(clockRootD η j t x)^2) := by
    calc
      ∑ j,(clockRootD μ j t x)^2 ≤
          ∑ j,((1-a)*(clockRootD ρ j t x)^2+
            a*(clockRootD η j t x)^2) := by
        apply Finset.sum_le_sum
        intro j hj
        exact hroot j
      _ = _ := by rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
  have hg : 1 ≤ clockAxisG d := by
    have hq := order_pos hd
    unfold clockAxisG
    have : 0 < (order d)⁻¹ := inv_pos.mpr hq
    linarith
  have hxsub : x-1 ≤ 0 := by linarith [hx.2]
  have harg : 2*clockAxisG d*t*(x-1) ≤ 2*t*(x-1) := by
    have hh : 0 ≤ 2*t*(clockAxisG d-1) := by positivity
    have hprod := mul_nonpos_of_nonneg_of_nonpos hh hxsub
    nlinarith
  have hexp : Real.exp (2*t*(x-1))-
      Real.exp (2*clockAxisG d*t*(x-1)) ≥ 0 :=
    sub_nonneg.mpr (Real.exp_le_exp.mpr harg)
  have htpos : 0 ≤ 2*t := by positivity
  have hcoef1 : 0 ≤ 2*t*Real.exp (2*clockAxisG d*t*(x-1)) :=
    mul_nonneg htpos (Real.exp_pos _).le
  have hcoef2 :
      0 ≤ 2*t*((Real.exp (2*t*(x-1))-
        Real.exp (2*clockAxisG d*t*(x-1)))/(d:ℝ)) := by
    positivity
  unfold clockConvexNonlinearIntegrand
  calc
    _ ≤ 2*t*(Real.exp (2*clockAxisG d*t*(x-1))*
          ((1-a)*(clockRootD ρ i t x)^2+a*(clockRootD η i t x)^2)+
        (Real.exp (2*t*(x-1))-Real.exp (2*clockAxisG d*t*(x-1)))/(d:ℝ)*
          ((1-a)*(∑ j,(clockRootD ρ j t x)^2)+
            a*(∑ j,(clockRootD η j t x)^2))) := by
      apply mul_le_mul_of_nonneg_left _ htpos
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left (hroot i) (Real.exp_pos _).le
      · exact mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (1-a)*clockConvexNonlinearIntegrand d ρ i t x+
          a*clockConvexNonlinearIntegrand d η i t x := by
      unfold clockConvexNonlinearIntegrand
      ring

theorem clockConvexNonlinear_mix (hd : 2 ≤ d)
    (hsμ : Standard μ) (hsρ : Standard ρ) (hsη : Standard η)
    (ht : 0 < t)
    (hdiag : ∀ j : Fin d,
      diagonal μ j = (1-a)*diagonal ρ j+a*diagonal η j)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (i : Fin d) :
    clockConvexNonlinear d μ i t ≤
      (1-a)*clockConvexNonlinear d ρ i t+
        a*clockConvexNonlinear d η i t := by
  have hμ := clockConvexNonlinearIntegrand_int hd hsμ ht i
  have hρ := clockConvexNonlinearIntegrand_int hd hsρ ht i
  have hη := clockConvexNonlinearIntegrand_int hd hsη ht i
  unfold clockConvexNonlinear
  calc
    _ ≤ ∫ x in (0:ℝ)..1,
        (1-a)*clockConvexNonlinearIntegrand d ρ i t x+
          a*clockConvexNonlinearIntegrand d η i t x := by
      apply intervalIntegral.integral_mono_on zero_le_one hμ
      · exact (hρ.const_mul (1-a)).add (hη.const_mul a)
      · intro x hx
        exact clockConvexNonlinearIntegrand_mix hd hsμ hsρ hsη ht
          hdiag ha ha' i x hx
    _ = _ := by
      rw [intervalIntegral.integral_add
        (hρ.const_mul (1-a)) (hη.const_mul a)]
      rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]

theorem clockResidual_mix (hd : 2 ≤ d)
    (hsμ : Standard μ) (hsρ : Standard ρ) (hsη : Standard η)
    (ht : 0 < t) (i : Fin d) (A : ℝ)
    (hdiag : ∀ j : Fin d,
      diagonal μ j = (1-a)*diagonal ρ j+a*diagonal η j)
    (ha : 0 ≤ a) (ha' : a ≤ 1) :
    clockResidual hd hsμ t i A ≤
      (1-a)*clockResidual hd hsρ t i A+
        a*clockResidual hd hsη t i A := by
  rw [clockResidual_eq_convexParts hd hsμ ht i A,
    clockResidual_eq_convexParts hd hsρ ht i A,
    clockResidual_eq_convexParts hd hsη ht i A]
  rw [clockConvexAffinePart_mix hd i A ht hdiag]
  have hn := clockConvexNonlinear_mix hd hsμ hsρ hsη ht hdiag ha ha' i
  linarith
#print axioms clockResidual_mix
end
end Landau.Sharp
