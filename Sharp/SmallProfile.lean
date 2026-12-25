module
public import Sharp.SmallCost
public import Sharp.CurveComparison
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


theorem curve_pass {C : ℝ} (hv : MomentFlow ν) (ht : 0 < t)
    (hc : PolynomialCost ν C b a)
    (hn : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → 0 ≤ C-b*s+a*s^2) :
    ScaledD ν t ≤ (d:ℝ)+C-b*scale t+a*scale t^2 := by
  have hd := hv.dim
  have hs := scale_range ht
  have hp : 0 ≤ (d:ℝ)+C-b*scale t+a*scale t^2 := by
    linarith only [Nat.cast_nonneg (α := ℝ) d,hn _ hs.1.le hs.2.le]
  refine cap_of_smoothed hv ht hp fun n => ?_
  let M := flowCoeff ν (regR n) (regS n)
  let U := flowLog ν (regR n) (regS n)
  have hf := hv.smoothed (b := t) (rescaling_reg n) (le_refl 0)
  have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.le).mpr
    (hf.rate_integrable ht.le)
  have he : 0 < Real.exp (2*t)-1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by linarith))
  rw [decayCap,le_div_iff₀ he,mul_comm]
  apply curve_compare ht (along M U) (rate M U) hi (fun x hx => hf.balance hx)
  apply (ae_restrict_iff' measurableSet_Icc).mp
  filter_upwards [hf.regular_ae ht.le] with x hreg
  intro hx hv'
  have hs' := scale_range hx
  have hw := hn _ hs'.1.le hs'.2.le
  have hu : C-b*scale x+a*scale x^2 ≤ (Real.exp (2*x)-1)*along M U x-(d:ℝ) := by
    linarith only [hv']
  have hsq := div_le_div_of_nonneg_right (pow_le_pow_left₀ hw hu 2) (Nat.cast_nonneg d)
  have hcost := hc x hx n hreg
  unfold sliceCost sliceValue at hcost
  dsimp only [M,U] at hcost hsq ⊢
  linarith only [hcost,hsq]

theorem plane_profile {ν : Curve 2} (hv : MomentFlow ν) (ht : 0 < t) :
    ScaledD ν t ≤ (2:ℝ)+2-(11/5)*scale t+(4/5)*scale t^2 := by
  rw [← Nat.cast_ofNat (R := ℝ) (n := 2)]
  apply curve_pass hv ht (planar_cost hv)
  intro s _ hs
  nlinarith [sq_nonneg (s-1)]

theorem space_profile {ν : Curve 3} (hv : MomentFlow ν) (ht : 0 < t) :
    ScaledD ν t ≤ (3:ℝ)+58/25-(187/100)*scale t+(2/5)*scale t^2 := by
  rw [← Nat.cast_ofNat (R := ℝ) (n := 3)]
  apply curve_pass hv ht (spatial_cost hv)
  intro s _ hs
  nlinarith [sq_nonneg s]

#print axioms curve_pass
#print axioms plane_profile
#print axioms space_profile

end
end Landau.Sharp
