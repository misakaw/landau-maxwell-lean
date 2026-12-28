module
public import Sharp.ThinCurve28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Thin

open Landau.Dynamics Landau.Velocity.Atom


variable {δ K : ℝ}

theorem direct (hv : MomentFlow ν) (ht : 0 < t)
    (hm : MinDiffusion (ν 0) δ) (hδ : 0 < δ) (hz : δ ≤ Landau.Sharp.width d)
    (hr : 4*t ≤ δ) :
    ScaledD ν t ≤ (d:ℝ)+8*t/δ := by
  have hd := hv.dim
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hp : (0:ℝ) < d := by linarith
  have hq := order_pos hd
  have hs := (scale_range ht).1
  let m := 1/order d
  let k := (1+m)/δ
  have hm₀ : 0 ≤ m := by unfold m; positivity
  have hm₁ : m ≤ 1 := by unfold m; field_simp; unfold order; linarith
  have hn : (d:ℝ)/order d = 1+m := by unfold m; field_simp; unfold order; ring
  have hq' : m/(1+m) = 1/(d:ℝ) := by rw [← hn]; unfold m; field_simp
  have hk : 0 < k := by unfold k; positivity
  have he (r : ℝ) : scale r = δ*(k*scale r)/(1+m) := by unfold k; field_simp
  have hi : (1+m)*scale t ≤ 4*t := by
    have h₀ : scale t ≤ 2*t := by unfold scale; linarith only [Real.add_one_le_exp (-2*t)]
    nlinarith only [h₀,hm₁,hs]
  have hb : k*scale t ≤ 4*t/δ := by
    unfold k
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hi hδ.le
  have hk' : k*scale t ≤ 1 := hb.trans ((div_le_one hδ).mpr hr)
  apply (ramp hv ht ⟨hm₀,hm₁⟩ hq' hk hk' (fun r hr hx n hreg =>
    ramp_load hv hr n hreg hm hδ hz hx (he r))).trans
  rw [mul_assoc 2 k]
  exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 2)).trans_eq
    (by ring))

/-- At every positive time the excess over d tends uniformly to zero
when the lower bound on diffusivity is large compared to the time. -/
theorem outer (hv : MomentFlow ν) (ht : 0 < t) (hk : 16 ≤ K)
    (h : ∀ i, K*t ≤ diffusivity (ν 0) i) :
    ScaledD ν t ≤ (d:ℝ)+32/K := by
  have hk' : 0 < K := by linarith
  have hm := min_of_lower hv (mul_pos hk' ht).le h
  have hδ : 0 < K*t/4 := by positivity
  have hp : 4*t ≤ K*t/4 := by nlinarith only [hk,ht]
  have hu : K*t/4 ≤ Landau.Sharp.width d := by
    unfold Landau.Sharp.width
    split_ifs <;> linarith only [hm.2.1]
  have hw := min_of_lower hv hδ.le (fun i => le_trans
    (show K*t/4 ≤ K*t by linarith only [hδ]) (h i))
  exact (direct hv ht hw hδ hu hp).trans_eq (by field_simp; ring)

theorem outside (hv : MomentFlow ν) (ht : 0 < t)
    (h : ∀ i, 64*t ≤ diffusivity (ν 0) i) :
    ScaledD ν t ≤ (d:ℝ)+1/2 := by
  exact (outer hv ht (by norm_num : (16:ℝ) ≤ 64) h).trans_eq (by norm_num)

#print axioms direct
#print axioms outer
#print axioms outside

end Thin

end
end Landau.Sharp
