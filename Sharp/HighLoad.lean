module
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


theorem high_load (hd : 4 ≤ d) (hv : MomentFlow ν) (ht : 0 < t)
    (n : ℕ) (hr : Regular (flowLog ν (regR n) (regS n) t))
    (hm : MinDiffusion (ν 0) δ) (hp : 0 < δ) (hz : δ ≤ 3/5)
    {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (he : scale t = δ*x/(1+1/order d)) :
    sliceCost ν n t ≤ x*rampSource (1/order d) x/(1+1/order d) := by
  let m := 1/order d
  have hd' : (4:ℝ) ≤ d := by exact_mod_cast hd
  have hq := order_pos hv.dim
  have h₀ : 0 ≤ m := by unfold m; positivity
  have h₁ : m ≤ 1/3 := by unfold m;field_simp;unfold order;linarith
  have hn : (d:ℝ)/order d = 1+m := by unfold m;field_simp;unfold order;ring
  have h₂ : 2/order d = 2*m := by unfold m;ring
  have h₃ : 1/(2*order d) = m/2 := by unfold m;ring
  have hs := scale_range ht
  have hu := sub_nonneg.mpr hm.2.1
  have ha : 0 < δ+(1-δ)*scale t := add_pos_of_pos_of_nonneg hp (mul_nonneg hu hs.1.le)
  have hb : (δ+(1-δ)*scale t)*scale t ≤ bandClock d δ t := by
    refine le_trans ?_ (bandClock_lower hv.dim hp.le hm.2.1 ht.le)
    unfold scale
    exact le_of_eq (by ring)
  have hw := band_cost hv ht n hr hm ha hb
  have ht' := tangent_heat (by omega : 3 ≤ d) ht.le
  rw [hn,h₂] at ht'
  rw [h₃] at hw
  have hg : 0 ≤ (3+m/2)*scale t/(δ+(1-δ)*scale t)-5/2*scale t^2 := by
    rw [sub_nonneg,le_div_iff₀ ha]
    have hi : δ+(1-δ)*scale t ≤ 1 := by linarith only [mul_le_of_le_one_right hu hs.2.le]
    refine (mul_le_of_le_one_right (by positivity) hi).trans ?_
    nlinarith [hs.1,hs.2,mul_nonneg h₀ hs.1.le]
  have hc := ramp_high (m := m) ⟨h₀,h₁⟩ ⟨hp.le,hz⟩ hx hp he
  exact hw.trans ((mul_le_mul_of_nonneg_right ht' hg).trans hc)

#print axioms high_load

end
end Landau.Sharp
