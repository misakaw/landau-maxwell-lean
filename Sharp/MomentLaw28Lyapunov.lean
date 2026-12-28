module
public import Sharp.MomentLaw28Cap
@[expose] public section

namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace MomentLaw28

theorem cappedExp_backward_le {d : ℕ} (R η : ℝ) (hR : 0 < R)
    (hη : 0 ≤ η) (hη' : η ≤ 1/4) (M : Fin d → ℝ)
    (hM : ∀ i, 0 ≤ M i ∧ M i ≤ 2) (x : Space d) :
    Landau.Velocity.backward M
      (radialLift (d := d) (fun s => cappedExp η R s)) x ≤
        4*(d:ℝ)*η*cappedExp η R (r2 x) := by
  have hformula := radialLift_backward M (cappedExp_smooth η R) x
  rw [cappedExp_deriv,cappedExp_second_deriv] at hformula
  have hdim : (∑ _i : Fin d, (2:ℝ)) = 2*(d:ℝ) := by simp; ring
  let s : ℝ := r2 x
  let p : ℝ := capSlope R s
  let q : ℝ := deriv (capSlope R) s
  let E : ℝ := cappedExp η R s
  have hs : 0 ≤ s := r2_nonneg x
  have hp0 : 0 ≤ p := (capSlope_bounds R s).1
  have hp1 : p ≤ 1 := (capSlope_bounds R s).2
  have hq : q ≤ 0 := capSlope_deriv_nonpos hR
  have hMsum : (∑ i, M i) ≤ 2*(d:ℝ) := by
    calc
      (∑ i, M i) ≤ ∑ _i : Fin d, (2:ℝ) :=
        Finset.sum_le_sum fun i _ => (hM i).2
      _ = 2*(d:ℝ) := by rw [← hdim]
  have hQ : (∑ i, M i*(x i)^2) ≤ 2*s := by
    calc
      (∑ i, M i*(x i)^2) ≤ ∑ i, 2*(x i)^2 :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hM i).2 (sq_nonneg _)
      _ = 2*s := by dsimp [s,r2]; rw [← Finset.mul_sum]
  have hηp : 0 ≤ η*p := mul_nonneg hη hp0
  have h4η : 4*η ≤ 1 := by nlinarith [hη']
  have hηp_le : 4*η*p ≤ 1 := by
    calc
      4*η*p ≤ (4*η)*1 := mul_le_mul_of_nonneg_left hp1 (by positivity)
      _ ≤ 1 := by nlinarith [h4η]
  have hE : 0 < E := by dsimp [E]; exact Real.exp_pos _
  let B : ℝ := 2*(∑ i, M i)*η*p - 2*s*η*p +
    4*(∑ i, M i*(x i)^2)*(η*q + η^2*p^2)
  have hB : B ≤ 4*(d:ℝ)*η := by
    have hQ0 : 0 ≤ ∑ i, M i*(x i)^2 := by
      apply Finset.sum_nonneg
      intro i hi
      exact mul_nonneg (hM i).1 (sq_nonneg (x i))
    have hqterm : 4*(∑ i, M i*(x i)^2)*η*q ≤ 0 := by
      have hcoef : 0 ≤ 4*(∑ i, M i*(x i)^2)*η := by
        exact mul_nonneg (mul_nonneg (by norm_num) hQ0) hη
      exact mul_nonpos_of_nonneg_of_nonpos
        hcoef hq
    have hpterm : 4*(∑ i, M i*(x i)^2)*η^2*p^2 ≤ 8*s*η^2*p^2 := by
      have hcoef : 0 ≤ η^2*p^2 := by positivity
      nlinarith [mul_le_mul_of_nonneg_right hQ hcoef]
    have hcancel : -2*s*η*p + 8*s*η^2*p^2 ≤ 0 := by
      have h2s : 0 ≤ 2*s := by positivity
      have hprod : 0 ≤ 2*s*η*p*(1-4*η*p) := by
        calc
          0 ≤ (2*s)*(η*p)*(1-4*η*p) :=
            mul_nonneg (mul_nonneg h2s hηp) (by linarith [hηp_le])
          _ = 2*s*η*p*(1-4*η*p) := by ring
      nlinarith
    dsimp [B]
    have hfirst : 2*(∑ i, M i)*η*p ≤ 4*(d:ℝ)*η := by
      have hηple : η*p ≤ η := by nlinarith [hη, hp0, hp1]
      calc
        2*(∑ i, M i)*η*p = (∑ i, M i)*(2*(η*p)) := by ring
        _ ≤ (2*(d:ℝ))*(2*(η*p)) :=
          mul_le_mul_of_nonneg_right hMsum (by positivity)
        _ = 4*(d:ℝ)*(η*p) := by ring
        _ ≤ 4*(d:ℝ)*η :=
          mul_le_mul_of_nonneg_left hηple (by positivity)
    calc
      2*(∑ i, M i)*η*p - 2*s*η*p +
          4*(∑ i, M i*(x i)^2)*(η*q + η^2*p^2)
        ≤ 2*(∑ i, M i)*η*p - 2*s*η*p +
            4*(∑ i, M i*(x i)^2)*η*q + 8*s*η^2*p^2 := by
              rw [mul_add]
              linarith
      _ ≤ 2*(∑ i, M i)*η*p + (-2*s*η*p + 8*s*η^2*p^2) := by linarith [hqterm]
      _ ≤ 4*(d:ℝ)*η := by linarith [hfirst,hcancel]
  calc
    Landau.Velocity.backward M
        (radialLift (d := d) (fun s => cappedExp η R s)) x = E*B := by
          rw [hformula]
          dsimp [E,B,s,p,q]
          ring
    _ ≤ E*(4*(d:ℝ)*η) := by
      calc
        E*B = B*E := by ring
        _ ≤ (4*(d:ℝ)*η)*E := mul_le_mul_of_nonneg_right hB hE.le
        _ = E*(4*(d:ℝ)*η) := by ring
    _ = 4*(d:ℝ)*η*cappedExp η R (r2 x) := by dsimp [E,s]; ring

end MomentLaw28

end
end Landau.Sharp
