module
public import Sharp.Drift28Project
public import Sharp.Response28Rate
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Dual

open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

variable {n m l : ℕ} {f g : Space d → ℝ} {i j : Fin d}

namespace Delta

theorem trace_temp (hs : Standard μ) (t : ℝ) :
    (∑ i, clockTemp μ t i) = (d:ℝ) := by
  simp only [clockTemp,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_sub_distrib,
    hs.trace,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one,sub_self,mul_zero,add_zero]

theorem pres_temp (hd : 2 ≤ d) (hs : Standard μ) (t : ℝ) (i : Fin d) :
    prescribed μ t i = (1/order d)*others (clockTemp μ t) i := by
  rw [others,trace_temp hs]
  have hq := order_pos hd
  unfold prescribed clockTemp diffusivity
  field_simp
  unfold order
  ring

theorem temp_parts (μ : Measure (Space d)) (t : ℝ) (i : Fin d) :
    clockTemp μ t i = clockVar μ t i + meanSq μ t i := by
  unfold clockVar meanSq
  ring

def tempHalf (μ : Measure (Space d)) (t : ℝ) (i : Fin d) :=
  clockVarHalf μ t i - 2*meanSq μ t i

theorem tempHalf_eq (μ : Measure (Space d)) (t : ℝ) (i : Fin d) :
    tempHalf μ t i = relaxationRate d*(1-clockTemp μ t i)/2 := by
  unfold tempHalf clockVarHalf meanSq
  ring

theorem tempHalf_split (hd : 2 ≤ d) (hs : Standard μ) (t : ℝ) (i : Fin d) :
    tempHalf μ t i = 2*(prescribed μ t i-clockTemp μ t i) := by
  rw [tempHalf,← change_rate hd hs,changeRate,← pres_temp hd hs]
  ring

theorem half_eq (hd : 2 ≤ d) (hs : Standard μ) (t : ℝ) (i : Fin d) :
    clockVarHalf μ t i = 2*(prescribed μ t i-clockVar μ t i) := by
  have hh := tempHalf_split hd hs t i
  rw [tempHalf,temp_parts μ] at hh
  linarith only [hh]

theorem tempHalf_sum (hs : Standard μ) (t : ℝ) : ∑ i, tempHalf μ t i = 0 := by
  simp only [tempHalf_eq,← Finset.sum_div,← Finset.mul_sum,Finset.sum_sub_distrib,
    trace_temp hs,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_one,sub_self,mul_zero,zero_div]

theorem pres_rate (hd : 2 ≤ d) (hs : Standard μ) (t : ℝ) (i : Fin d) :
    driftRate (prescribed μ t) (order d) i = 2*(1/order d)*others (tempHalf μ t) i := by
  rw [others,tempHalf_sum hs,tempHalf_eq,driftRate,pres_temp hd hs,others,trace_temp hs]
  have hq := order_pos hd
  unfold relaxationRate
  field_simp
  unfold order
  ring

theorem temp_diff (μ : Measure (Space d)) (t : ℝ) (i : Fin d) :
    HasDerivAt (fun s => clockTemp μ s i) (2*tempHalf μ t i) t := by
  have ht := ((((hasDerivAt_id' t).const_mul (-relaxationRate d)).exp).mul_const
    (Velocity.diagonal μ i-1)).const_add 1
  apply ht.congr_deriv
  rw [tempHalf_eq]
  unfold clockTemp thermalFactor
  ring

theorem tempHalf_diff (hd : 2 ≤ d) (hs : Standard μ) (t : ℝ) (i : Fin d) :
    HasDerivAt (fun s => tempHalf μ s i)
      (2*driftRate (prescribed μ t) (order d) i - 4*tempHalf μ t i) t := by
  have hh := (((prescribed_derivative μ i t).sub (temp_diff μ t i)).const_mul 2)
  have he : (fun s => tempHalf μ s i) =
      fun s => 2*(prescribed μ s i-clockTemp μ s i) := funext fun s => tempHalf_split hd hs s i
  rw [he]
  apply hh.congr_deriv
  ring

#print axioms pres_rate
#print axioms tempHalf_diff

end Delta

end Dual

end
end Landau.Sharp
