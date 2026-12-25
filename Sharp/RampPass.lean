module
public import Sharp.RampScalar
public import Sharp.CubicComparison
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


theorem interval_curve (hv : MomentFlow ν) (ht : 0 < t)
    {D : ℝ}
    (hn : ∀ x, 0 < x → x ≤ t → 0 ≤ A*scale x+B*scale x^2+D*scale x^3)
    (hc : ∀ x, 0 < x → x ≤ t → ∀ n, Regular (flowLog ν (regR n) (regS n) x) →
      sliceCost ν n x ≤ 2*A*scale x+3*B*scale x^2+4*D*scale x^3+
        (A*scale x+B*scale x^2+D*scale x^3)^2/(d:ℝ))
    (he₁ : A*scale t+B*scale t^2+D*scale t^3 ≤ 1) :
    ScaledD ν t ≤ (d:ℝ)+1 := by
  refine cap_of_smoothed hv ht (by positivity) fun n => ?_
  let M := flowCoeff ν (regR n) (regS n)
  let U := flowLog ν (regR n) (regS n)
  have hf := hv.smoothed (b := t) (rescaling_reg n) (le_refl 0)
  have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.le).mpr
    (hf.rate_integrable ht.le)
  have he : 0 < Real.exp (2*t)-1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by linarith))
  rw [decayCap,le_div_iff₀ he,mul_comm]
  apply le_trans (b := (d:ℝ)+A*scale t+B*scale t^2+D*scale t^3) _ (by linarith only [he₁])
  apply cubic_compare ht (along M U) (rate M U) hi (fun x hx => hf.balance hx)
  apply (ae_restrict_iff' measurableSet_Icc).mp
  filter_upwards [hf.regular_ae ht.le,ae_restrict_mem measurableSet_Icc] with x hreg hi
  intro hx hv'
  have hw := hn x hx hi.2
  have hu : A*scale x+B*scale x^2+D*scale x^3 ≤
      (Real.exp (2*x)-1)*along M U x-(d:ℝ) := by linarith only [hv']
  have hsq := div_le_div_of_nonneg_right (pow_le_pow_left₀ hw hu 2) (Nat.cast_nonneg d)
  have hcost := hc x hx hi.2 n hreg
  unfold sliceCost sliceValue at hcost
  dsimp only [M,U] at hcost hsq ⊢
  linarith only [hcost,hsq]

theorem ramp_cap (hv : MomentFlow ν) (ht : 0 < t) {m k : ℝ}
    (hm : m ∈ Icc (0:ℝ) 1) (hd : m/(1+m) = 1/(d:ℝ))
    (hk : 0 < k) (hk' : k * scale t ≤ 1)
    (hc : ∀ r, 0 < r → k*scale r ∈ Icc (0:ℝ) 1 →
      ∀ n, Regular (flowLog ν (regR n) (regS n) r) →
        sliceCost ν n r ≤ k*scale r*rampSource m (k*scale r)/(1+m)) :
    ScaledD ν t ≤ (d:ℝ)+1 := by
  let A := rampA m*k
  let B := -rampB m*k^2
  let D := rampC m*k^3
  have he (s : ℝ) : A*s+B*s^2+D*s^3 = k*s*rampFactor m (k*s) := by
    unfold A B D rampFactor
    ring
  have hw (r) (hr : 0 < r) (hrt : r ≤ t) : k*scale r ∈ Icc (0:ℝ) 1 := by
    have hs : scale r ≤ scale t := sub_le_sub_left
      (Real.exp_le_exp.mpr (by linarith only [hrt])) _
    exact ⟨mul_nonneg hk.le (scale_range hr).1.le,(mul_le_mul_of_nonneg_left hs hk.le).trans hk'⟩
  apply interval_curve (A := A) (B := B) (D := D) hv ht
  · intro x hx hxt
    rw [he]
    exact (ramp_range hm (hw x hx hxt)).1
  · intro x hx hxt n hr
    apply (hc x hx (hw x hx hxt) n hr).trans
    rw [he]
    let z := k*scale x
    have hp : 0 < 1+m := by linarith [hm.1]
    have hh : z*rampSource m z/(1+m) =
        z*(2*rampA m-3*rampB m*z+4*rampC m*z^2) + m/(1+m)*(z*rampFactor m z)^2 := by
      unfold rampSource
      field_simp
    rw [hh,hd,one_div,inv_mul_eq_div]
    unfold z A B D
    exact le_of_eq (by ring)
  rw [he]
  exact (ramp_range hm (hw t ht le_rfl)).2

#print axioms interval_curve
#print axioms ramp_cap

end
end Landau.Sharp
