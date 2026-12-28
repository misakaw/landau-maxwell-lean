module
public import Sharp.AxisExplicit
public import Sharp.SpeedIntegral

@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000

variable {d : ℕ} {μ : Measure (Space d)} {t k : ℝ} {i : Fin d}

namespace Speed

/-- The explicit axis formula is exactly the integrand used in the speed budget.
The only remaining input is the pointwise estimate on the clock root. -/
theorem clock_axis_bound (hd : 2 ≤ d) (hs : Standard μ) (ht : 0 < t)
    (i : Fin d) (hH : 0 ≤ order d)
    (hi : diagonal μ i - 1 ≤ order d)
    (hk : ∀ x ∈ Icc (0:ℝ) 1,
      2*t*(clockRootD μ i t x)^2 ≤ relaxationRate d*x/2*k) :
    clockCoordSpeed hd hs i t ≤
      bound μ i (clockAxisG d) t (order d) k := by
  have hg : 0 ≤ clockAxisG d := by
    unfold clockAxisG
    positivity
  have hJ (j : Fin d) : IntervalIntegrable
      (clockAxisJ μ j t) volume 0 1 :=
    clockAxisJ_intervalIntegrable hd hs j ht
  have he (j : Fin d) (x : ℝ) :
      clockAxisJ μ j t x =
        2*Real.exp (2*clockAxisG d*t*(x-1)) *
          (((1/(2*Real.sqrt t)+clockAxisG d*(x-1)*Real.sqrt t)*
              Real.sqrt (prescribed μ (t*x) j)+
              Real.sqrt t*clockRootD μ j t x)^2+
            (x-1)*prescribed μ (t*x) j/(2*order d)) := rfl
  have hb := integral_bound (μ := μ) (d := d) hd hs ht hg i hH hi hk
    (J := fun j => clockAxisJ μ j t) hJ he
  calc
    clockCoordSpeed hd hs i t =
        clockSpeedSq μ t / (d:ℝ) +
          Real.exp (-2*clockAxisG d*t) *
            (clockAxisG d^2-1/(2*order d*t))*(diagonal μ i-1) +
          ∫ x in (0:ℝ)..1,
            clockAxisJ μ i t x-(∑ j,clockAxisJ μ j t x)/(d:ℝ) :=
      clockCoordSpeed_explicit hd hs i ht
    _ ≤ bound μ i (clockAxisG d) t (order d) k := hb

theorem diagonal_le_dim (hs : Standard μ) (i : Fin d) :
    diagonal μ i ≤ (d:ℝ) := by
  have h := Finset.single_le_sum (s := Finset.univ) (f := diagonal μ)
    (fun j _ => hs.diag_nonneg j) (Finset.mem_univ i)
  rw [hs.trace] at h
  exact h

theorem clock_axis_bound_std (hd : 2 ≤ d) (hs : Standard μ) (ht : 0 < t)
    (i : Fin d) (k : ℝ)
    (hk : ∀ x ∈ Icc (0:ℝ) 1,
      2*t*(clockRootD μ i t x)^2 ≤ relaxationRate d*x/2*k) :
    clockCoordSpeed hd hs i t ≤
      bound μ i (clockAxisG d) t (order d) k := by
  have hq := order_pos hd
  have hdim : (d:ℝ) = order d+1 := by simp [order]
  exact clock_axis_bound hd hs ht i hq.le
    (by linarith [diagonal_le_dim hs i]) hk

/-- In a direction of diffusivity δ, the root estimate supplies the
interpolation factor λt/(δ+λt) in the budget. -/
theorem clock_axis_bound_hot (hd : 2 ≤ d) (hs : Standard μ) (ht : 0 < t)
    (i : Fin d) {δ : ℝ} (hδ : diffusivity μ i = δ) (hδ1 : δ ≤ 1) :
    clockCoordSpeed hd hs i t ≤
      bound μ i (clockAxisG d) t (order d)
        (relaxationRate d*t/(δ+relaxationRate d*t)) := by
  apply clock_axis_bound_std hd hs ht i _
  intro x hx
  exact Speed.hot_factor hd hs ht hx hδ hδ1

/-- Every direction also admits the coarse factor k=1 bound. -/
theorem clock_axis_bound_cold (hd : 2 ≤ d) (hs : Standard μ) (ht : 0 < t)
    (i : Fin d) :
    clockCoordSpeed hd hs i t ≤
      bound μ i (clockAxisG d) t (order d) 1 := by
  apply clock_axis_bound_std hd hs ht i 1
  intro x hx
  exact Speed.root_rough hd hs ht hx i

#print axioms clock_axis_bound
#print axioms clock_axis_bound_hot
#print axioms clock_axis_bound_cold

end Speed

end
end Landau.Sharp
