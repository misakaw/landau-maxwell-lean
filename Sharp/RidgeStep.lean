module
public import Sharp.CreditBox
public import Sharp.FlatBox
public import Sharp.RidgeBox
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval
open Landau.Dynamics
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

theorem trace_cost {d : ℕ} {ν : Curve d} {t a : ℝ}
    (hv : MomentFlow ν) (ht : 0 < t) (n : ℕ)
    (hr : Regular (flowLog ν (regR n) (regS n) t))
    (ha : 0 < a)
    (hf : ∀ i, a * scale t * info (flowLog ν (regR n) (regS n) t) i ≤ 1) :
    sliceCost ν n t ≤ heatRatio d t *
      ((3+1/(2*order d))*scale t/a - 5/2*scale t^2) := by
  have hd := hv.dim
  have hq := order_pos hd
  have hp := thermalFactor_pos d t
  have hs := (scale_range ht).1
  let y := ((d:ℝ)/order d)*(thermalFactor d t * Real.exp (2*t)^2)
  have hy : 0 ≤ y := by unfold y; positivity
  obtain ⟨hT,htr,hi,_⟩ := physical_signed_source hd hv ht.le n hr
  have hc := cold_trace hd hT htr hp.le (thermal_strict hd ht) hi
  have hK : 0 ≤ y * scale t^2 := by positivity
  have hh : ∀ i, y*scale t^2 * info (flowLog ν (regR n) (regS n) t) i ≤
      y*scale t/a := by
    intro i
    have hprod := hf i
    have hB : 0 ≤ y*scale t/a := by positivity
    have hfact : y*scale t^2*info (flowLog ν (regR n) (regS n) t) i =
        (y*scale t/a)*(a*scale t*info (flowLog ν (regR n) (regS n) t) i) := by
      field_simp
    rw [hfact]
    exact mul_le_of_le_one_right hB hprod
  apply le_of_mul_le_mul_left _ hq
  apply (signed_load hv ht n hr).trans
  apply (cold_cost hd hT htr hc hK hh).trans
  have he : 3*(d:ℝ)-5/2 = order d*(3+1/(2*order d)) := by
    field_simp
    unfold order
    ring
  rw [he]
  unfold y heatRatio
  exact le_of_eq (by ring)


theorem ridge_scalar {m a s : ℝ} (hm : m ∈ Icc (0:ℝ) (1/5)) (hs : s ∈ Icc (0:ℝ) 1)
    (ha : a ∈ Ioc (0:ℝ) 1)
    (hc : (1+m)^2*(1-2*m*s)*(3+m/2-5/2*s*a) ≤ a * ridgeSource m s)
    {R : ℝ} (hr : R ≤ (1+m)*(1-2*m*s)) :
    R*((3+m/2)*s/a-5/2*s^2) ≤ s*ridgeSource m s/(1+m) := by
  have hp := ha.1
  have hn := hm.1
  have hx := hs.1
  have hh : 0 ≤ (3+m/2)*s/a-5/2*s^2 := by
    rw [sub_nonneg,le_div_iff₀ hp]
    exact (mul_le_of_le_one_right (by positivity) ha.2).trans
      (by nlinarith [hs.2,mul_nonneg hx hn])
  apply (mul_le_mul_of_nonneg_right hr hh).trans
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hc hx]

theorem ridge_step {d : ℕ} {ν : Curve d} {t a : ℝ}
    (hd : 3 ≤ d) (hv : MomentFlow ν) (ht : 0 < t) (n : ℕ)
    (hr : Regular (flowLog ν (regR n) (regS n) t))
    {m : ℝ} (hm : m ∈ Icc (0:ℝ) (1/5)) (he : m = 1/order d)
    (ha : a ∈ Ioc (0:ℝ) 1)
    (hf : ∀ i, a * scale t * info (flowLog ν (regR n) (regS n) t) i ≤ 1)
    (hc : (1+m)^2*(1-2*m*scale t)*(3+m/2-5/2*scale t*a) ≤ a * ridgeSource m (scale t)) :
    sliceCost ν n t ≤ scale t*ridgeSource m (scale t)/(1+m) := by
  have hq := order_pos hv.dim
  have hn : (d:ℝ)/order d=1+m := by rw [he];field_simp;unfold order;ring
  have he' : 2/order d=2*m := by rw [he];ring
  have ha' : 1/(2*order d)=m/2 := by rw [he];ring
  have h := trace_cost hv ht n hr ha.1 hf
  have hw := tangent_heat hd ht.le
  rw [hn,he'] at hw
  rw [ha'] at h
  exact h.trans (ridge_scalar hm ⟨(scale_range ht).1.le,(scale_range ht).2.le⟩ ha hc hw)

#print axioms ridge_step

end
end Landau.Sharp
