module
public import Sharp.LateScalar
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval
open Landau.Dynamics
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {d : ℕ} {ν : Curve d} {t a b : ℝ}



theorem maxwell_band (hv : MomentFlow ν) (ht : 0 ≤ t) {r s : ℝ}
    (hs : Rescaling r s) (i : Fin d) : flowCoeff ν r s t i ∈
      Icc (1-r^2*thermalFactor d t) (1+1/order d*thermalFactor d t) := by
  have hd := hv.dim
  have hn := hv.normal 0 le_rfl
  have hq := order_pos hd
  have hR := thermalFactor_pos d t
  have hu : diffusivity (ν 0) i ≤ 1+1/order d := by
    rw [diffusivity,div_le_iff₀ hq,add_mul,div_mul_cancel₀ _ hq.ne',order]
    linarith only [hn.diag_nonneg i]
  rw [flowCoeff,hv.prescribed_eq ht,smoothedCoeff,prescribed]
  constructor
  · linarith only [hs.2.2,mul_nonneg (mul_nonneg (sq_nonneg r) hR.le)
      (hn.diffusivity_nonneg hd i)]
  have hh : r^2 ≤ 1 := by linarith only [hs.2.1,hs.2.2]
  linarith only [hs.2.2,mul_le_mul_of_nonneg_left hu (mul_nonneg (sq_nonneg r) hR.le),
    mul_le_mul_of_nonneg_right hh (show 0 ≤ 1/order d*thermalFactor d t by positivity)]

theorem late_slice (hv : MomentFlow ν) (ht : lastTime d ≤ t) {r s : ℝ}
    (hs : Rescaling r s) [IsProbabilityMeasure (law (flowLog ν r s t))]
    (h : Regular (flowLog ν r s t)) :
    2*(Real.exp (2*t)-1) * along (flowCoeff ν r s) (flowLog ν r s) t +
      (Real.exp (2*t)-1)^2 * (along (flowCoeff ν r s) (flowLog ν r s) t +
        rate (flowCoeff ν r s) (flowLog ν r s) t / 2) ≤ (d:ℝ)+1 := by
  have hd := hv.dim
  have ht₀ := (lastTime_pos hd).le.trans ht
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hq : 1 ≤ order d := by unfold order; linarith
  have hq₀ := order_pos hd
  have hl : 1/order d ≤ 1 := (div_le_iff₀ hq₀).mpr (by linarith)
  have hr : r^2 < 1 := by linarith only [hs.2.1,hs.2.2]
  have he : 3*(d:ℝ)*r^2 + (r^2+1/order d)/2 ≤ order d*7 := by
    have hq' : order d = (d:ℝ)-1 := rfl
    linarith only [mul_le_mul_of_nonneg_left hr.le (Nat.cast_nonneg (α := ℝ) d),
      hr,hl,hq',hd']
  apply late_scalar hd ht (sq_nonneg r) hr
  exact band_rate hd h _ ht₀ (sq_nonneg r) hr (by positivity) (by norm_num)
    he (fun i => (maxwell_band hv ht₀ hs i).1) (fun i => (maxwell_band hv ht₀ hs i).2)

#print axioms maxwell_band
#print axioms late_slice
end
end Landau.Sharp
