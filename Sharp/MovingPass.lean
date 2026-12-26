module
public import Sharp.MovingSource
public import Sharp.RampPass
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval
open Landau.Dynamics
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000


variable {d : ℕ} {ν : Curve d} {t a b : ℝ}

variable {δ A B : ℝ}


theorem start_cap (hv : MomentFlow ν) (ht : 0 < t) {m k : ℝ}
    (hm : m ∈ Icc (0:ℝ) 1) (hd : m/(1+m) = 1/(d:ℝ))
    (hk : 0 < k) (hk' : k * scale t ≤ 1)
    (hc : ∀ r, 0 < r → k*scale r ∈ Icc (0:ℝ) 1 →
      ∀ n, Regular (flowLog ν (regR n) (regS n) r) →
        sliceCost ν n r ≤ k*scale r*startSource m (k*scale r)/(1+m)) :
    ScaledD ν t ≤ (d:ℝ)+1 := by
  let A := startA m*k
  let B := -startB m*k^2
  let D := startC m*k^3
  have he (s : ℝ) : A*s+B*s^2+D*s^3 = k*s*startFactor m (k*s) := by
    unfold A B D startFactor
    ring
  have hw (r) (hr : 0 < r) (hrt : r ≤ t) : k*scale r ∈ Icc (0:ℝ) 1 := by
    have hs : scale r ≤ scale t := sub_le_sub_left
      (Real.exp_le_exp.mpr (by linarith only [hrt])) _
    exact ⟨mul_nonneg hk.le (scale_range hr).1.le,(mul_le_mul_of_nonneg_left hs hk.le).trans hk'⟩
  apply interval_curve (A := A) (B := B) (D := D) hv ht
  · intro x hx hxt
    rw [he]
    exact (start_range hm (hw x hx hxt)).1
  · intro x hx hxt n hr
    apply (hc x hx (hw x hx hxt) n hr).trans
    rw [he]
    let z := k*scale x
    have hp : 0 < 1+m := by linarith [hm.1]
    have hh : z*startSource m z/(1+m) =
        z*(2*startA m-3*startB m*z+4*startC m*z^2) + m/(1+m)*(z*startFactor m z)^2 := by
      unfold startSource
      field_simp
    rw [hh,hd,one_div,inv_mul_eq_div]
    unfold z A B D
    exact le_of_eq (by ring)
  rw [he]
  exact (start_range hm (hw t ht le_rfl)).2


end
end Landau.Sharp
