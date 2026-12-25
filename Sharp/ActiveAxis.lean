module
public import Sharp.CostWitness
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


/-- Fraction of the time-dependent bound spent by a single direction. -/
def loadAxis (ν : Curve d) (n : ℕ) (x : ℝ) (i : Fin d) :=
  ((d:ℝ)/order d)*(thermalFactor d x * Real.exp (2*x)^2) *
       scale x^2 * info (flowLog ν (regR n) (regS n) x) i

theorem load_range (hv : MomentFlow ν) (ht : 0 < t) (n : ℕ) (i : Fin d) :
    loadAxis ν n t i ∈ Icc (0:ℝ) 1 := by
  have hr := thermalFactor_pos d t
  have hq := order_pos hv.dim
  exact ⟨mul_nonneg (by positivity) (energy_nonneg _ _),damped_axes hv ht n i⟩

theorem signed_load (hv : MomentFlow ν) (ht : 0 < t) (n : ℕ)
    (hr : Regular (flowLog ν (regR n) (regS n) t)) :
    order d * sliceCost ν n t ≤
      ∑ i, (3*sourceTemperature ν n i-5/2)*loadAxis ν n t i := by
  let M := flowCoeff ν (regR n) (regS n)
  let U := flowLog ν (regR n) (regS n)
  let Y := along M U t
  let P := rate M U t
  let W := ∑ i, (3*sourceTemperature ν n i-5/2)*info (U t) i
  let E := Real.exp (2*t)-1
  let q := order d
  let R := thermalFactor d t
  let K := ((d:ℝ)/q)*(R * Real.exp (2*t)^2)*scale t^2
  have hd := hv.dim
  have hp : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hq : 0 < q := order_pos hd
  have hs : P/2+Y+Y^2/(d:ℝ) ≤ (d:ℝ)/q*R/q*W :=
    (physical_signed_source hd hv ht.le n hr).2.2.2
  have he : E = Real.exp (2*t)*scale t := by
    unfold E scale
    rw [mul_sub,mul_one,← Real.exp_add,neg_mul,add_neg_cancel,Real.exp_zero]
  have hu : sliceCost ν n t = E^2 * (P/2+Y+Y^2/(d:ℝ)) := by
    change 2*E*Y + E^2*(Y+P/2) + (E*Y-(d:ℝ))^2/(d:ℝ) - (d:ℝ) = _
    field_simp
    ring
  rw [hu]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs (sq_nonneg E)) hq.le).trans ?_
  have heq : q*(E^2*((d:ℝ)/q*R/q*W)) = K*W := by
    rw [he]
    unfold K
    field_simp
  rw [heq]
  unfold W
  rw [Finset.mul_sum]
  exact (Finset.sum_congr rfl fun i _ => mul_left_comm K _ _).le

theorem active_axis (hv : MomentFlow ν) (ht : 0 < t) (n : ℕ)
    (hr : Regular (flowLog ν (regR n) (regS n) t)) {C : ℝ}
    (h : C < sliceCost ν n t) :
    ∃ i, order d * C * sourceTemperature ν n i <
      (d:ℝ)*(3*sourceTemperature ν n i-5/2)*loadAxis ν n t i := by
  have hd := hv.dim
  have hp : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have htr := (physical_signed_source hd hv ht.le n hr).2.1
  have hs := mul_lt_mul_of_pos_left ((mul_lt_mul_of_pos_left h
    (order_pos hd)).trans_le (signed_load hv ht n hr)) hp
  rw [Finset.mul_sum] at hs
  by_contra! hh
  have he := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hh i)
  rw [← Finset.mul_sum, htr] at he
  simp only [← mul_assoc] at hs he
  linarith only [he,hs]

#print axioms signed_load
#print axioms active_axis

end
end Landau.Sharp
