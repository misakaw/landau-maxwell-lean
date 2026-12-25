module
public import Sharp.StripArch
public import Sharp.BandCost
public import Sharp.RatioTangent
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


theorem ratio_nonneg {s m : ℝ} (hs : 0 ≤ s) (ht : s ≤ 1) (hm : 0 ≤ m) :
    0 ≤ (3+m/2)*s/(3/5+2/5*s)-5/2*s^2 := by
  have hb : 3/5+2/5*s ≤ 1 := by linarith
  rw [sub_nonneg,le_div_iff₀ (by positivity)]
  exact (mul_le_of_le_one_right (by positivity) hb).trans
    (by nlinarith [mul_nonneg hs (sub_nonneg.mpr ht)])

theorem strip_high (hd : 3 ≤ d) (hv : MomentFlow ν) (ht : 0 < t)
    (hm : MinDiffusion (ν 0) (3/5)) : ScaledD ν t ≤ (d:ℝ)+1 := by
  let m := 1/order d
  have hd' : (3:ℝ) ≤ d := by exact_mod_cast hd
  have hp : (0:ℝ) < d := by linarith
  have hq := order_pos hv.dim
  have hm₀ : 0 ≤ m := by unfold m;positivity
  have hm₁ : m ≤ 1/2 := by unfold m;field_simp;unfold order;linarith
  have hn : (d:ℝ)/order d = 1+m := by unfold m;field_simp;unfold order;ring
  have hq' : m/(1+m) = 1/(d:ℝ) := by rw [← hn];unfold m;field_simp
  have he : 2/order d = 2*m := by unfold m;ring
  have he' : 1/(2*order d) = m/2 := by unfold m;ring
  have hc : PolynomialCost ν (archBase m) (archSlope m) (archBend m) := by
    intro x hx n hr
    have hs := scale_range hx
    have ha : (0:ℝ) < 3/5+2/5*scale x := by have := hs.1;positivity
    have hf : (3/5+2/5*scale x)*scale x ≤ bandClock d (3/5) x := by
      refine le_trans ?_ (bandClock_lower hv.dim (by norm_num) (by norm_num : (3:ℝ)/5 ≤ 1) hx.le)
      unfold scale
      exact le_of_eq (by ring)
    have hh := band_cost hv hx n hr hm ha hf
    have hj := tangent_heat hd hx.le
    rw [hn,he] at hj
    rw [he'] at hh
    have hw := arch_certificate hs.1.le hs.2.le hm₀ hm₁
    rw [hq',one_div,inv_mul_eq_div] at hw
    exact hh.trans ((mul_le_mul_of_nonneg_right hj
      (ratio_nonneg hs.1.le hs.2.le hm₀)).trans hw)
  have hu := curve_pass hv ht hc (fun _ h₁ h₂ => (arch_range h₁ h₂ hm₀ hm₁).1)
  have hi := (arch_range (scale_range ht).1.le (scale_range ht).2.le hm₀ hm₁).2
  linarith only [hu,hi]

#print axioms strip_high

end
end Landau.Sharp
