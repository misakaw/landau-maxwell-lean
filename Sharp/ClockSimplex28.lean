module
public import Sharp.ClockConvex28
public import Landau.TwoBeams
public import Mathlib.Analysis.Convex.Jensen

@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Atom Landau.Velocity.Walk
open MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000

variable {d : ℕ} {μ : Measure (Space d)} {t a x : ℝ}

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
  have hr : 1 / ((1-a)*p+a*q) ≤ (1-a)/p+a/q := by
    have hprod : 1 ≤ ((1-a)*p+a*q)*((1-a)/p+a/q) := by
      field_simp [hp.ne',hq.ne']
      nlinarith [mul_nonneg (mul_nonneg ha (sub_nonneg.mpr ha'))
        (sq_nonneg (p-q))]
    exact (div_le_iff₀ hm).2 (by simpa [mul_comm] using hprod)
  have hId (x : ℝ) (hx : x ≠ 0) : (1-x)^2/x = 1/x-2+x := by
    field_simp
    ring
  rw [hId _ hm.ne', hId _ hp.ne', hId _ hq.ne']
  have hcancel : (1-a)*(1/p-2+p)+a*(1/q-2+q) -
      (1/((1-a)*p+a*q)-2+((1-a)*p+a*q)) =
      ((1-a)/p+a/q)-1/((1-a)*p+a*q) := by ring
  linarith [hr]

private theorem rootDsq_convexOn :
    ConvexOn ℝ (Set.Ioi (0:ℝ)) (fun p : ℝ => (1-p)^2/p) := by
  refine ⟨convex_Ioi 0, ?_⟩
  intro p hp q hq α β hα hβ hab
  have hβ1 : β ≤ 1 := by linarith
  have hαeq : α=1-β := by linarith
  have h := rootDsq_mix_convex p q β hp hq hβ hβ1
  simpa [smul_eq_mul,hαeq] using h

private theorem weighted_affine_values {ι : Type*} [Fintype ι]
    (w p : ι → ℝ) (hw : ∑ k,w k=1) (c0 c1 : ℝ) :
    c0+c1*(∑ k,w k*p k)=∑ k,w k*(c0+c1*p k) := by
  have heq : ∑ k,w k*(c0+c1*p k) =
      (∑ k,w k)*c0+c1*(∑ k,w k*p k) := by
    calc
      _ = ∑ k,(w k*c0+c1*(w k*p k)) := by
        apply Finset.sum_congr rfl
        intro k hk
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib,Finset.sum_mul,← Finset.mul_sum]
  calc
    _ = (∑ k,w k)*c0+c1*(∑ k,w k*p k) := by rw [hw];ring
    _ = _ := heq.symm

private theorem diagonal_affine_mix {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (τ : ι → Measure (Space d))
    (hw : ∑ k,w k=1)
    (hdiag : ∀ i, diagonal μ i=∑ k,w k*diagonal (τ k) i)
    (i : Fin d) (c0 c1 : ℝ) :
    c0+c1*diagonal μ i=
      ∑ k,w k*(c0+c1*diagonal (τ k) i) := by
  rw [hdiag i]
  exact weighted_affine_values w (fun k => diagonal (τ k) i) hw c0 c1

theorem prescribed_finite_mix {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (τ : ι → Measure (Space d))
    (hw : ∑ k,w k=1)
    (hdiag : ∀ i, diagonal μ i=∑ k,w k*diagonal (τ k) i)
    (x : ℝ) (i : Fin d) :
    prescribed μ (t*x) i = ∑ k,w k*prescribed (τ k) (t*x) i := by
  let θ := thermalFactor d (t*x)
  let c0 := 1+θ*((d:ℝ)/order d-1)
  let c1 := -θ/order d
  have hμ : prescribed μ (t*x) i=c0+c1*diagonal μ i := by
    unfold prescribed diffusivity
    dsimp [c0,c1,θ]
    ring
  have hτ (k : ι) :
      prescribed (τ k) (t*x) i=c0+c1*diagonal (τ k) i := by
    unfold prescribed diffusivity
    dsimp [c0,c1,θ]
    ring
  rw [hμ,diagonal_affine_mix w τ hw hdiag i c0 c1]
  exact Finset.sum_congr rfl fun k hk => by rw [hτ k]

theorem clockRootD_square_finite_mix {ι : Type*} [Fintype ι]
    (hd : 2 ≤ d) (hsμ : Standard μ)
    (τ : ι → Measure (Space d)) (hsτ : ∀ k, Standard (τ k)) (w : ι → ℝ)
    (hw0 : ∀ k, 0 ≤ w k) (hw1 : ∑ k,w k=1)
    (hdiag : ∀ j, diagonal μ j=∑ k,w k*diagonal (τ k) j)
    (ht : 0 < t) (hx : 0 < x) (i : Fin d) :
    (clockRootD μ i t x)^2 ≤
      ∑ k,w k*(clockRootD (τ k) i t x)^2 := by
  have hpres := prescribed_finite_mix (t:=t) w τ hw1 hdiag x i
  have hpμ : 0 < prescribed μ (t*x) i :=
    prescribed_strict hd hsμ (mul_pos ht hx) i
  have hpτ (k : ι) : 0 < prescribed (τ k) (t*x) i :=
    prescribed_strict hd (hsτ k) (mul_pos ht hx) i
  have hJ :
      (1-prescribed μ (t*x) i)^2/prescribed μ (t*x) i ≤
        ∑ k,w k*((1-prescribed (τ k) (t*x) i)^2/
          prescribed (τ k) (t*x) i) := by
    rw [hpres]
    simpa only [smul_eq_mul] using
      rootDsq_convexOn.map_sum_le (t:=Finset.univ)
        (w:=w) (p:=fun k => prescribed (τ k) (t*x) i)
        (fun k hk => hw0 k) hw1 (fun k hk => Set.mem_Ioi.mpr (hpτ k))
  have hc : 0 ≤ (relaxationRate d*x)^2/4 := by positivity
  rw [clockRootD_square hd hsμ ht hx i]
  calc
    (relaxationRate d*x)^2/4*
        ((1-prescribed μ (t*x) i)^2/prescribed μ (t*x) i) ≤
      (relaxationRate d*x)^2/4*
        (∑ k,w k*((1-prescribed (τ k) (t*x) i)^2/
          prescribed (τ k) (t*x) i)) :=
      mul_le_mul_of_nonneg_left hJ hc
    _ = ∑ k,w k*((relaxationRate d*x)^2/4*
        ((1-prescribed (τ k) (t*x) i)^2/
          prescribed (τ k) (t*x) i)) := by
      simpa using weighted_affine_values w
        (fun k => (1-prescribed (τ k) (t*x) i)^2/
          prescribed (τ k) (t*x) i) hw1 0 ((relaxationRate d*x)^2/4)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [clockRootD_square hd (hsτ k) ht hx i]

private theorem clockConvexLinearSource_finite_mix {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (τ : ι → Measure (Space d))
    (hw : ∑ k,w k=1)
    (hdiag : ∀ i, diagonal μ i=∑ k,w k*diagonal (τ k) i)
    (x : ℝ) (i : Fin d) :
    clockConvexLinearSource d μ i t x =
      ∑ k,w k*clockConvexLinearSource d (τ k) i t x := by
  let g := clockAxisG d
  let ac := 1/(4*t)+g*(x-1)+g^2*(x-1)^2*t+(x-1)/(2*order d)
  let bc := 1+2*g*(x-1)*t
  let r := relaxationRate d*x/2
  let K := bc*r
  have hp := prescribed_finite_mix (t:=t) w τ hw hdiag x i
  have hμ : clockConvexLinearSource d μ i t x =
      K+(ac-K)*prescribed μ (t*x) i := by
    unfold clockConvexLinearSource
    dsimp [g,ac,bc,r,K]
    ring
  have hτ (k : ι) : clockConvexLinearSource d (τ k) i t x =
      K+(ac-K)*prescribed (τ k) (t*x) i := by
    unfold clockConvexLinearSource
    dsimp [g,ac,bc,r,K]
    ring
  rw [hμ,hp]
  calc
    K+(ac-K)*(∑ k,w k*prescribed (τ k) (t*x) i) =
        ∑ k,w k*(K+(ac-K)*prescribed (τ k) (t*x) i) :=
      weighted_affine_values w (fun k => prescribed (τ k) (t*x) i) hw K (ac-K)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [← hτ k]

private theorem clockConvexAffineIntegrand_finite_mix {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (τ : ι → Measure (Space d))
    (hw : ∑ k,w k=1)
    (hdiag : ∀ i, diagonal μ i=∑ k,w k*diagonal (τ k) i)
    (x : ℝ) (i : Fin d) :
    clockConvexAffineIntegrand d μ i t x =
      ∑ k,w k*clockConvexAffineIntegrand d (τ k) i t x := by
  have hsource (j : Fin d) :
      clockConvexLinearSource d μ j t x =
        ∑ k,w k*clockConvexLinearSource d (τ k) j t x :=
    clockConvexLinearSource_finite_mix (t:=t) w τ hw hdiag x j
  have hsum :
      (∑ j,clockConvexLinearSource d μ j t x) =
        ∑ k,w k*(∑ j,clockConvexLinearSource d (τ k) j t x) := by
    calc
      _ = ∑ j,∑ k,w k*clockConvexLinearSource d (τ k) j t x := by
        apply Finset.sum_congr rfl
        intro j hj
        exact hsource j
      _ = ∑ k,∑ j,w k*clockConvexLinearSource d (τ k) j t x := by
        rw [Finset.sum_comm]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [← Finset.mul_sum]
  have hcontrast :
      clockConvexLinearSource d μ i t x-
        (∑ j,clockConvexLinearSource d μ j t x)/(d:ℝ) =
      ∑ k,w k*(clockConvexLinearSource d (τ k) i t x-
        (∑ j,clockConvexLinearSource d (τ k) j t x)/(d:ℝ)) := by
    rw [hsource i,hsum]
    calc
      (∑ k,w k*clockConvexLinearSource d (τ k) i t x)-
          (∑ k,w k*(∑ j,clockConvexLinearSource d (τ k) j t x))/(d:ℝ) =
        ∑ k,(w k*clockConvexLinearSource d (τ k) i t x-
          w k*((∑ j,clockConvexLinearSource d (τ k) j t x)/(d:ℝ))) := by
            rw [Finset.sum_div,← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl
            intro k hk
            ring
      _ = _ := by
        apply Finset.sum_congr rfl
        intro k hk
        ring
  unfold clockConvexAffineIntegrand
  rw [hcontrast]
  exact weighted_affine_values w
    (fun k => clockConvexLinearSource d (τ k) i t x-
      (∑ j,clockConvexLinearSource d (τ k) j t x)/(d:ℝ))
    hw (Real.exp (2*t*(x-1))/t)
      (2*Real.exp (2*clockAxisG d*t*(x-1)))

private theorem simplexAffineIntegrand_int (hd : 2 ≤ d) (μ : Measure (Space d))
    {t : ℝ} (ht : 0 < t) (i : Fin d) :
    IntervalIntegrable (clockConvexAffineIntegrand d μ i t) volume 0 1 := by
  have hp (j : Fin d) : Continuous (fun x : ℝ => prescribed μ (t*x) j) :=
    (prescribed_cont μ j).comp (continuous_const.mul continuous_id)
  have hq : (d:ℝ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (lt_of_lt_of_le (by norm_num) hd))
  have htne : t ≠ 0 := ht.ne'
  have hc : ContinuousOn (clockConvexAffineIntegrand d μ i t) (Icc (0:ℝ) 1) := by
    unfold clockConvexAffineIntegrand clockConvexLinearSource
    fun_prop
  exact hc.intervalIntegrable_of_Icc zero_le_one

private theorem simplexRootD_cont_x (hd : 2 ≤ d) (μ : Measure (Space d))
    (hs : Standard μ) {t : ℝ} (ht : 0 < t) (j : Fin d) :
    ContinuousOn (fun x : ℝ => clockRootD μ j t x) (Icc (0:ℝ) 1) := by
  have hc : ContinuousOn (fun x : ℝ => (t,x)) (Icc (0:ℝ) 1) :=
    (continuous_const.prodMk continuous_id).continuousOn
  have hh := (clockRootD_cont hd hs j).comp hc (fun x hx => ⟨ht,hx⟩)
  exact hh.congr fun x hx => by simp

private theorem simplexNonlinearIntegrand_int (hd : 2 ≤ d) (μ : Measure (Space d))
    (hs : Standard μ) {t : ℝ} (ht : 0 < t) (i : Fin d) :
    IntervalIntegrable (clockConvexNonlinearIntegrand d μ i t) volume 0 1 := by
  have hr (j : Fin d) :
      ContinuousOn (fun x : ℝ => clockRootD μ j t x) (Icc (0:ℝ) 1) :=
    simplexRootD_cont_x hd μ hs ht j
  have hc : ContinuousOn (clockConvexNonlinearIntegrand d μ i t) (Icc (0:ℝ) 1) := by
    unfold clockConvexNonlinearIntegrand
    fun_prop
  exact hc.intervalIntegrable_of_Icc zero_le_one

private theorem clockConvexNonlinearIntegrand_finite_mix {ι : Type*} [Fintype ι]
    (hd : 2 ≤ d) (hsμ : Standard μ)
    (τ : ι → Measure (Space d)) (hsτ : ∀ k, Standard (τ k))
    (w : ι → ℝ) (hw0 : ∀ k, 0 ≤ w k) (hw1 : ∑ k,w k=1)
    (hdiag : ∀ j, diagonal μ j=∑ k,w k*diagonal (τ k) j)
    (ht : 0 < t) (i : Fin d) (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    clockConvexNonlinearIntegrand d μ i t x ≤
      ∑ k,w k*clockConvexNonlinearIntegrand d (τ k) i t x := by
  by_cases hx0 : x=0
  · subst x
    simp [clockConvexNonlinearIntegrand,clockRootD,clockRoot]
  have hxpos : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
  have hroot (j : Fin d) :
      (clockRootD μ j t x)^2 ≤
        ∑ k,w k*(clockRootD (τ k) j t x)^2 :=
    clockRootD_square_finite_mix hd hsμ τ hsτ w hw0 hw1 hdiag ht hxpos j
  have hsum :
      (∑ j,(clockRootD μ j t x)^2) ≤
        ∑ k,w k*(∑ j,(clockRootD (τ k) j t x)^2) := by
    calc
      ∑ j,(clockRootD μ j t x)^2 ≤
          ∑ j,∑ k,w k*(clockRootD (τ k) j t x)^2 := by
        apply Finset.sum_le_sum
        intro j hj
        exact hroot j
      _ = ∑ k,∑ j,w k*(clockRootD (τ k) j t x)^2 := by
        rw [Finset.sum_comm]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [← Finset.mul_sum]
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
          (∑ k,w k*(clockRootD (τ k) i t x)^2)+
        (Real.exp (2*t*(x-1))-Real.exp (2*clockAxisG d*t*(x-1)))/(d:ℝ)*
          (∑ k,w k*(∑ j,(clockRootD (τ k) j t x)^2))) := by
      apply mul_le_mul_of_nonneg_left _ htpos
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left (hroot i) (Real.exp_pos _).le
      · exact mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = ∑ k,w k*(2*t*(Real.exp (2*clockAxisG d*t*(x-1))*
          (clockRootD (τ k) i t x)^2+
        (Real.exp (2*t*(x-1))-Real.exp (2*clockAxisG d*t*(x-1)))/(d:ℝ)*
          (∑ j,(clockRootD (τ k) j t x)^2))) := by
      calc
        _ = (2*t*Real.exp (2*clockAxisG d*t*(x-1)))*
              (∑ k,w k*(clockRootD (τ k) i t x)^2)+
            (2*t*((Real.exp (2*t*(x-1))-
              Real.exp (2*clockAxisG d*t*(x-1)))/(d:ℝ)))*
              (∑ k,w k*(∑ j,(clockRootD (τ k) j t x)^2)) := by ring
        _ = ∑ k,((2*t*Real.exp (2*clockAxisG d*t*(x-1)))*
              (w k*(clockRootD (τ k) i t x)^2)+
            (2*t*((Real.exp (2*t*(x-1))-
              Real.exp (2*clockAxisG d*t*(x-1)))/(d:ℝ)))*
              (w k*(∑ j,(clockRootD (τ k) j t x)^2))) := by
          rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
        _ = _ := by
          apply Finset.sum_congr rfl
          intro k hk
          ring_nf

theorem clockConvexNonlinear_finite_mix {ι : Type*} [Fintype ι]
    (hd : 2 ≤ d) (hsμ : Standard μ)
    (τ : ι → Measure (Space d)) (hsτ : ∀ k, Standard (τ k))
    (w : ι → ℝ) (hw0 : ∀ k, 0 ≤ w k) (hw1 : ∑ k,w k=1)
    (hdiag : ∀ j, diagonal μ j=∑ k,w k*diagonal (τ k) j)
    (ht : 0 < t) (i : Fin d) :
    clockConvexNonlinear d μ i t ≤
      ∑ k,w k*clockConvexNonlinear d (τ k) i t := by
  have hμ := simplexNonlinearIntegrand_int hd μ hsμ ht i
  have hτ (k : ι) := simplexNonlinearIntegrand_int hd (τ k) (hsτ k) ht i
  have hsumInt : IntervalIntegrable
      (fun x : ℝ => ∑ k,w k*clockConvexNonlinearIntegrand d (τ k) i t x)
      volume 0 1 := by
    have hsumFun : IntervalIntegrable
        (∑ k : ι, fun x : ℝ => w k*clockConvexNonlinearIntegrand d (τ k) i t x)
        volume 0 1 := by
      apply IntervalIntegrable.sum Finset.univ
      intro k hk
      exact (hτ k).const_mul (w k)
    exact hsumFun.congr (by intro x hx; simp)
  unfold clockConvexNonlinear
  calc
    _ ≤ ∫ x in (0:ℝ)..1,
        ∑ k,w k*clockConvexNonlinearIntegrand d (τ k) i t x := by
      apply intervalIntegral.integral_mono_on zero_le_one hμ hsumInt
      intro x hx
      exact clockConvexNonlinearIntegrand_finite_mix
        hd hsμ τ hsτ w hw0 hw1 hdiag ht i x hx
    _ = ∑ k,w k*(∫ x in (0:ℝ)..1,
          clockConvexNonlinearIntegrand d (τ k) i t x) := by
      rw [intervalIntegral.integral_finsetSum
        (fun k hk => (hτ k).const_mul (w k))]
      apply Finset.sum_congr rfl
      intro k hk
      rw [intervalIntegral.integral_const_mul]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k hk
      rfl

theorem clockConvexAffinePart_finite_mix {ι : Type*} [Fintype ι]
    (hd : 2 ≤ d) (w : ι → ℝ) (τ : ι → Measure (Space d))
    (hw : ∑ k,w k=1)
    (hdiag : ∀ i, diagonal μ i=∑ k,w k*diagonal (τ k) i)
    (ht : 0 < t) (i : Fin d) (A : ℝ) :
    clockConvexAffinePart d μ t i A =
      ∑ k,w k*clockConvexAffinePart d (τ k) t i A := by
  let c := Real.exp (-2*clockAxisG d*t)*
      (clockAxisG d^2-1/(2*order d*t))
  let e := 4*Real.exp (-2*t)^2
  let θ := thermalFactor d t
  let h0 := relaxationRate d*θ/2
  let h1 := 2*Real.exp (-2*t)^2-h0
  let v0 := 1-θ
  let v1 := θ-Real.exp (-2*t)^2
  have hhalfμ : clockVarHalf μ t i=h0+h1*diagonal μ i := by
    unfold clockVarHalf clockTemp
    dsimp [h0,h1,θ]
    ring
  have hhalfτ (k : ι) :
      clockVarHalf (τ k) t i=h0+h1*diagonal (τ k) i := by
    unfold clockVarHalf clockTemp
    dsimp [h0,h1,θ]
    ring
  have hvarμ : clockVar μ t i=v0+v1*diagonal μ i := by
    unfold clockVar clockTemp
    dsimp [v0,v1,θ]
    ring
  have hvarτ (k : ι) : clockVar (τ k) t i=v0+v1*diagonal (τ k) i := by
    unfold clockVar clockTemp
    dsimp [v0,v1,θ]
    ring
  have hhalf :
      clockVarHalf μ t i=∑ k,w k*clockVarHalf (τ k) t i := by
    rw [hhalfμ,diagonal_affine_mix w τ hw hdiag i h0 h1]
    exact Finset.sum_congr rfl fun k hk => by rw [hhalfτ k]
  have hvar :
      clockVar μ t i=∑ k,w k*clockVar (τ k) t i := by
    rw [hvarμ,diagonal_affine_mix w τ hw hdiag i v0 v1]
    exact Finset.sum_congr rfl fun k hk => by rw [hvarτ k]
  have hcor :
      c*(diagonal μ i-1)=∑ k,w k*(c*(diagonal (τ k) i-1)) := by
    have h := diagonal_affine_mix w τ hw hdiag i (-c) c
    calc
      _ = -c+c*diagonal μ i := by ring
      _ = ∑ k,w k*(-c+c*diagonal (τ k) i) := h
      _ = _ := by apply Finset.sum_congr rfl; intro k hk; ring
  have hdiagTerm :
      -(4*Real.exp (-2*t)^2*diagonal μ i)=
        ∑ k,w k*-(4*Real.exp (-2*t)^2*diagonal (τ k) i) := by
    calc
      _ = 0+(-4*Real.exp (-2*t)^2)*diagonal μ i := by ring
      _ = ∑ k,w k*(0+(-4*Real.exp (-2*t)^2)*diagonal (τ k) i) :=
        diagonal_affine_mix w τ hw hdiag i 0 (-4*Real.exp (-2*t)^2)
      _ = _ := by apply Finset.sum_congr rfl; intro k hk; ring
  have hintμ := simplexAffineIntegrand_int hd μ ht i
  have hintτ (k : ι) := simplexAffineIntegrand_int hd (τ k) ht i
  have hint :
      (∫ x in (0:ℝ)..1,clockConvexAffineIntegrand d μ i t x) =
        ∑ k,w k*(∫ x in (0:ℝ)..1,
          clockConvexAffineIntegrand d (τ k) i t x) := by
    calc
      _ = ∫ x in (0:ℝ)..1,
          ∑ k,w k*clockConvexAffineIntegrand d (τ k) i t x := by
        apply intervalIntegral.integral_congr
        rw [Set.uIcc_of_le zero_le_one]
        intro x hx
        exact clockConvexAffineIntegrand_finite_mix
          (t:=t) w τ hw hdiag x i
      _ = _ := by
        rw [intervalIntegral.integral_finsetSum
          (fun k hk => (hintτ k).const_mul (w k))]
        apply Finset.sum_congr rfl
        intro k hk
        rw [intervalIntegral.integral_const_mul]
  have hscaled (c0 : ℝ) (p : ι → ℝ) :
      c0*(∑ k,w k*p k)=∑ k,w k*(c0*p k) := by
    calc
      _ = ∑ k,c0*(w k*p k) := by rw [Finset.mul_sum]
      _ = _ := by apply Finset.sum_congr rfl; intro k hk; ring
  have hscaledNeg (p : ι → ℝ) :
      -(2*A*(∑ k,w k*p k))=∑ k,w k*-(2*A*p k) := by
    calc
      _ = (-2*A)*(∑ k,w k*p k) := by ring
      _ = ∑ k,w k*((-2*A)*p k) := hscaled (-2*A) p
      _ = _ := by apply Finset.sum_congr rfl; intro k hk; ring
  unfold clockConvexAffinePart
  rw [hcor,hint]
  simp only [sub_eq_add_neg]
  rw [hdiagTerm,hhalf,hvar]
  rw [hscaledNeg (fun k => clockVarHalf (τ k) t i),
    hscaled (A^2) (fun k => clockVar (τ k) t i)]
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  ring

theorem clockResidual_finite_mix {ι : Type*} [Fintype ι]
    (hd : 2 ≤ d) (hsμ : Standard μ)
    (τ : ι → Measure (Space d)) (hsτ : ∀ k, Standard (τ k))
    (w : ι → ℝ) (hw0 : ∀ k, 0 ≤ w k) (hw1 : ∑ k,w k=1)
    (hdiag : ∀ j, diagonal μ j=∑ k,w k*diagonal (τ k) j)
    (ht : 0 < t) (i : Fin d) (A : ℝ) :
    clockResidual hd hsμ t i A ≤
      ∑ k,w k*clockResidual hd (hsτ k) t i A := by
  rw [clockResidual_eq_convexParts hd hsμ ht i A]
  have ha := clockConvexAffinePart_finite_mix hd w τ hw1 hdiag ht i A
  have hn := clockConvexNonlinear_finite_mix hd hsμ τ hsτ w hw0 hw1
    hdiag ht i
  calc
    _ = ∑ k,w k*clockConvexAffinePart d (τ k) t i A+
          clockConvexNonlinear d μ i t := by rw [ha]
    _ ≤ ∑ k,w k*clockConvexAffinePart d (τ k) t i A+
          ∑ k,w k*clockConvexNonlinear d (τ k) i t :=
      add_le_add_right hn (∑ k,w k*clockConvexAffinePart d (τ k) t i A)
    _ = ∑ k,w k*(clockConvexAffinePart d (τ k) t i A+
          clockConvexNonlinear d (τ k) i t) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k hk
      ring
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [clockResidual_eq_convexParts hd (hsτ k) ht i A]

theorem beam_diagonal (j i : Fin d) :
    diagonal (Beams.pair j).start i =
      if i=j then (d:ℝ) else 0 := by
  unfold Velocity.diagonal
  rw [rawMoment,Beams.integral_pair]
  by_cases hij : i=j
  · subst i
    simp [Beams.tip, e, Real.mul_self_sqrt (Nat.cast_nonneg d)]
    ring
  · have hz : Beams.tip j i=0 := by
      have hji : j ≠ i := fun h => hij h.symm
      simp [Beams.tip,e,hji]
    have hji : j ≠ i := fun h => hij h.symm
    simp [hz,hij]

#print axioms beam_diagonal

private theorem prescribed_reindex (ρ : Measure (Space d)) (σ : Fin d ≃ Fin d)
    (hdiag : ∀ j, diagonal μ j=diagonal ρ (σ j)) (s : ℝ) (j : Fin d) :
    prescribed μ s j=prescribed ρ s (σ j) := by
  unfold prescribed diffusivity
  rw [hdiag j]

private theorem clockConvexLinearSource_reindex (ρ : Measure (Space d))
    (σ : Fin d ≃ Fin d) (hdiag : ∀ j, diagonal μ j=diagonal ρ (σ j))
    (s x : ℝ) (j : Fin d) :
    clockConvexLinearSource d μ j s x =
      clockConvexLinearSource d ρ (σ j) s x := by
  unfold clockConvexLinearSource
  rw [prescribed_reindex ρ σ hdiag (s*x) j]

private theorem clockRootD_reindex (ρ : Measure (Space d))
    (σ : Fin d ≃ Fin d) (hdiag : ∀ j, diagonal μ j=diagonal ρ (σ j))
    (s x : ℝ) (j : Fin d) :
    clockRootD μ j s x = clockRootD ρ (σ j) s x := by
  unfold clockRootD clockRoot Landau.Velocity.driftRate
  rw [prescribed_reindex ρ σ hdiag (s*x) j]

private theorem clockConvexAffineIntegrand_reindex (ρ : Measure (Space d))
    (σ : Fin d ≃ Fin d) (hdiag : ∀ j, diagonal μ j=diagonal ρ (σ j))
    (s x : ℝ) (i : Fin d) :
    clockConvexAffineIntegrand d μ i s x =
      clockConvexAffineIntegrand d ρ (σ i) s x := by
  have hsrc (j : Fin d) :
      clockConvexLinearSource d μ j s x =
        clockConvexLinearSource d ρ (σ j) s x :=
    clockConvexLinearSource_reindex ρ σ hdiag s x j
  have hsum :
      (∑ j,clockConvexLinearSource d μ j s x) =
        ∑ j,clockConvexLinearSource d ρ j s x := by
    calc
      _ = ∑ j,clockConvexLinearSource d ρ (σ j) s x := by
        apply Finset.sum_congr rfl
        intro j hj
        exact hsrc j
      _ = _ := σ.sum_comp (fun j => clockConvexLinearSource d ρ j s x)
  unfold clockConvexAffineIntegrand
  rw [hsrc i,hsum]

private theorem clockConvexAffinePart_reindex (ρ : Measure (Space d))
    (σ : Fin d ≃ Fin d)
    (hdiag : ∀ j, diagonal μ j=diagonal ρ (σ j))
    (i : Fin d) (A : ℝ) :
    clockConvexAffinePart d μ t i A =
      clockConvexAffinePart d ρ t (σ i) A := by
  have hhalf : clockVarHalf μ t i=clockVarHalf ρ t (σ i) := by
    unfold clockVarHalf clockTemp
    rw [hdiag i]
  have hvar : clockVar μ t i=clockVar ρ t (σ i) := by
    unfold clockVar clockTemp
    rw [hdiag i]
  have hint : (∫ x in (0:ℝ)..1,clockConvexAffineIntegrand d μ i t x) =
      ∫ x in (0:ℝ)..1,clockConvexAffineIntegrand d ρ (σ i) t x := by
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le zero_le_one]
    intro x hx
    exact clockConvexAffineIntegrand_reindex ρ σ hdiag t x i
  unfold clockConvexAffinePart
  rw [hdiag i,hint,hhalf,hvar]

private theorem clockConvexNonlinearIntegrand_reindex (ρ : Measure (Space d))
    (σ : Fin d ≃ Fin d) (hdiag : ∀ j, diagonal μ j=diagonal ρ (σ j))
    (s x : ℝ) (i : Fin d) :
    clockConvexNonlinearIntegrand d μ i s x =
      clockConvexNonlinearIntegrand d ρ (σ i) s x := by
  have hroot (j : Fin d) : clockRootD μ j s x=clockRootD ρ (σ j) s x :=
    clockRootD_reindex ρ σ hdiag s x j
  have hsum :
      (∑ j,(clockRootD μ j s x)^2) =
        ∑ j,(clockRootD ρ j s x)^2 := by
    calc
      _ = ∑ j,(clockRootD ρ (σ j) s x)^2 := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [hroot j]
      _ = _ := σ.sum_comp (fun j => (clockRootD ρ j s x)^2)
  unfold clockConvexNonlinearIntegrand
  rw [hroot i,hsum]

private theorem clockConvexNonlinear_reindex (ρ : Measure (Space d))
    (σ : Fin d ≃ Fin d)
    (hdiag : ∀ j, diagonal μ j=diagonal ρ (σ j))
    (i : Fin d) :
    clockConvexNonlinear d μ i t =
      clockConvexNonlinear d ρ (σ i) t := by
  unfold clockConvexNonlinear
  apply intervalIntegral.integral_congr
  rw [Set.uIcc_of_le zero_le_one]
  intro x hx
  exact clockConvexNonlinearIntegrand_reindex ρ σ hdiag t x i

theorem clockResidual_reindex (hd : 2 ≤ d) (hsμ : Standard μ)
    (ρ : Measure (Space d)) (hsρ : Standard ρ) (σ : Fin d ≃ Fin d)
    (hdiag : ∀ j, diagonal μ j=diagonal ρ (σ j))
    (ht : 0 < t) (i : Fin d) (A : ℝ) :
    clockResidual hd hsμ t i A = clockResidual hd hsρ t (σ i) A := by
  rw [clockResidual_eq_convexParts hd hsμ ht i A,
    clockResidual_eq_convexParts hd hsρ ht (σ i) A,
    clockConvexAffinePart_reindex ρ σ hdiag i A,
    clockConvexNonlinear_reindex ρ σ hdiag i]

theorem clockResidual_beam_reindex (hd : 2 ≤ d) (ht : 0 < t)
    (σ : Fin d ≃ Fin d) (j i : Fin d) (A : ℝ) :
    clockResidual hd (Beams.standard j) t i A =
      clockResidual hd (Beams.standard (σ j)) t (σ i) A := by
  apply clockResidual_reindex hd (Beams.standard j)
    (Beams.pair (σ j)).start (Beams.standard (σ j)) σ ?_ ht i A
  intro k
  rw [beam_diagonal,beam_diagonal]
  by_cases hkj : k=j
  · subst k
    simp
  · have hs : σ k ≠ σ j := fun h => hkj (σ.injective h)
    simp [hkj,hs]

theorem clockResidual_beam_diagcase (hd : 2 ≤ d) (ht : 0 < t)
    (j k : Fin d) (A : ℝ) :
    clockResidual hd (Beams.standard j) t j A =
      clockResidual hd (Beams.standard k) t k A := by
  simpa using clockResidual_beam_reindex hd ht (Equiv.swap j k) j j A

theorem clockResidual_beam_offdiag_to_canonical (hd : 2 ≤ d) (ht : 0 < t)
    (i j : Fin d) (hij : i ≠ j) (A : ℝ) :
    clockResidual hd (Beams.standard (⟨1, by omega⟩ : Fin d)) t
        (⟨0, by omega⟩ : Fin d) A =
      clockResidual hd (Beams.standard j) t i A := by
  let z : Fin d := ⟨0, by omega⟩
  let o : Fin d := ⟨1, by omega⟩
  by_cases hiz : i=z
  · subst i
    let σ : Equiv.Perm (Fin d) := Equiv.swap o j
    have hσz : σ z=z := by
      dsimp [σ]
      apply Equiv.swap_apply_of_ne_of_ne
      · intro h
        have : (0:ℕ)=1 := congrArg Fin.val h
        omega
      · exact (by simpa [z] using hij)
    have hσo : σ o=j := by
      dsimp [σ]
      exact Equiv.swap_apply_left o j
    simpa [hσz,hσo,z,o] using
      clockResidual_beam_reindex hd ht σ o z A
  · by_cases hjz : j=z
    · subst j
      let σ : Equiv.Perm (Fin d) := Equiv.swap z i * Equiv.swap o i
      have hzo : z ≠ o := by
        intro h
        have : (0:ℕ)=1 := congrArg Fin.val h
        omega
      have hzi : z ≠ i := Ne.symm hiz
      have hσz : σ z=i := by
        dsimp [σ]
        rw [Equiv.swap_apply_of_ne_of_ne hzo hzi,
          Equiv.swap_apply_left]
      have hσo : σ o=z := by
        dsimp [σ]
        rw [Equiv.swap_apply_left,Equiv.swap_apply_right]
      simpa [hσz,hσo,z,o] using
        clockResidual_beam_reindex hd ht σ o z A
    · let σ : Equiv.Perm (Fin d) := Equiv.swap z i * Equiv.swap o j
      have hzo : z ≠ o := by
        intro h
        have : (0:ℕ)=1 := congrArg Fin.val h
        omega
      have hzi : z ≠ i := Ne.symm hiz
      have hzj : z ≠ j := Ne.symm hjz
      have hji : j ≠ i := fun h => hij h.symm
      have hσz : σ z=i := by
        dsimp [σ]
        rw [Equiv.swap_apply_of_ne_of_ne hzo hzj,
          Equiv.swap_apply_left]
      have hσo : σ o=j := by
        dsimp [σ]
        rw [Equiv.swap_apply_left,
          Equiv.swap_apply_of_ne_of_ne (Ne.symm hzj) hji]
      simpa [hσz,hσo,z,o] using
        clockResidual_beam_reindex hd ht σ o z A

theorem clockResidual_beam_offdiag_eq (hd : 2 ≤ d) (ht : 0 < t)
    (i j k l : Fin d) (hij : i ≠ j) (hkl : k ≠ l) (A : ℝ) :
    clockResidual hd (Beams.standard j) t i A =
      clockResidual hd (Beams.standard l) t k A := by
  rw [← clockResidual_beam_offdiag_to_canonical hd ht i j hij A,
    clockResidual_beam_offdiag_to_canonical hd ht k l hkl A]

theorem clockResidual_beam_simplex (hd : 2 ≤ d)
    (hsμ : Standard μ) (ht : 0 < t) (i : Fin d) (A : ℝ) :
    clockResidual hd hsμ t i A ≤
      ∑ j : Fin d, (diagonal μ j/(d:ℝ))*
        clockResidual hd (Beams.standard j) t i A := by
  let w : Fin d → ℝ := fun j => diagonal μ j/(d:ℝ)
  let τ : Fin d → Measure (Space d) := fun j => (Beams.pair j).start
  have hdpos : 0 < (d:ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by norm_num) hd)
  have hw0 (j : Fin d) : 0 ≤ w j := by
    dsimp [w]
    exact div_nonneg (hsμ.diag_nonneg j) hdpos.le
  have hw1 : ∑ j,w j=1 := by
    dsimp [w]
    rw [← Finset.sum_div]
    rw [hsμ.trace,div_self (ne_of_gt hdpos)]
  have hdiag : ∀ k : Fin d,
      diagonal μ k=∑ j,w j*diagonal (τ j) k := by
    intro k
    simp only [w,τ,beam_diagonal]
    rw [Finset.sum_eq_single k]
    · simp [hdpos.ne']
    · intro j hj hjk
      have hkj : k ≠ j := Ne.symm hjk
      simp [hkj]
    · intro hk
      exact False.elim (hk (Finset.mem_univ k))
  have hfinite := clockResidual_finite_mix hd hsμ τ
    (fun j => Beams.standard j) w hw0 hw1 hdiag ht i A
  simpa [w,τ] using hfinite

theorem clockResidual_beam_two_price_bound (hd : 2 ≤ d)
    (hsμ : Standard μ) (ht : 0 < t) (i : Fin d) (A : ℝ) :
    clockResidual hd hsμ t i A ≤
      (diagonal μ i/(d:ℝ))*
          clockResidual hd (Beams.standard i) t i A+
        (∑ j ∈ Finset.univ.erase i, diagonal μ j/(d:ℝ))*
          clockResidual hd (Beams.standard (⟨1, by omega⟩ : Fin d)) t
            (⟨0, by omega⟩ : Fin d) A := by
  let w : Fin d → ℝ := fun j => diagonal μ j/(d:ℝ)
  let z : Fin d := ⟨0,by omega⟩
  let o : Fin d := ⟨1,by omega⟩
  have hsum :
      (∑ j : Fin d,w j*clockResidual hd (Beams.standard j) t i A) =
        w i*clockResidual hd (Beams.standard i) t i A+
          (∑ j ∈ Finset.univ.erase i,w j)*
            clockResidual hd (Beams.standard o) t z A := by
    calc
      _ = w i*clockResidual hd (Beams.standard i) t i A+
          ∑ j ∈ Finset.univ.erase i,
            w j*clockResidual hd (Beams.standard j) t i A :=
        (Finset.add_sum_erase Finset.univ
          (fun j => w j*clockResidual hd (Beams.standard j) t i A)
          (Finset.mem_univ i)).symm
      _ = _ := by
        apply congrArg (fun r =>
          w i*clockResidual hd (Beams.standard i) t i A+r)
        calc
          _ = ∑ j ∈ Finset.univ.erase i,
              w j*clockResidual hd (Beams.standard o) t z A := by
            apply Finset.sum_congr rfl
            intro j hj
            have hji : j ≠ i := Finset.ne_of_mem_erase hj
            rw [← clockResidual_beam_offdiag_to_canonical hd ht i j hji.symm A]
          _ = _ := by rw [Finset.sum_mul]
  have hbeam := clockResidual_beam_simplex hd hsμ ht i A
  rw [show (∑ j : Fin d, w j*clockResidual hd (Beams.standard j) t i A) =
      (∑ j : Fin d, (diagonal μ j/(d:ℝ))*
        clockResidual hd (Beams.standard j) t i A) by rfl] at hsum hbeam
  rw [hsum] at hbeam
  simpa [w,z,o] using hbeam

#print axioms clockResidual_finite_mix
#print axioms clockResidual_beam_simplex
#print axioms clockResidual_reindex
#print axioms clockResidual_beam_two_price_bound

end
end Landau.Sharp
