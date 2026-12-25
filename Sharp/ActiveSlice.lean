module
public import Sharp.ActiveAxis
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


/-- Joint constraints on the temperature and the Fisher information
of the same direction at an increasing violation. -/
theorem hot_load {T z : ℝ} (hd : 2 ≤ d) (hT : 0 ≤ T) (hD : T ≤ d)
    (hz : z ∈ Icc (0:ℝ) 1)
    (h : order d*(1+1/(d:ℝ))*T < (d:ℝ)*(3*T-5/2)*z) :
    1 < T ∧ 1+1/(d:ℝ) < (3+1/(2*order d))*z := by
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hp : (0:ℝ) < d := by linarith
  have hq := order_pos hd
  have hc : 0 < (d:ℝ)*(3*T-5/2)*z := lt_of_le_of_lt (by positivity) h
  have hw : 0 < (d:ℝ)*(3*T-5/2) := pos_of_mul_pos_left hc hz.1
  have hu := h.trans_le (mul_le_of_le_one_right hw.le hz.2)
  have ht : 1 < T := by
    have hq' : (d:ℝ)/2 ≤ order d*(1+1/(d:ℝ)) := by
      field_simp
      unfold order
      nlinarith
    have ha := (mul_le_mul_of_nonneg_right hq' hT).trans_lt hu
    apply lt_of_mul_lt_mul_left _ hp.le
    linarith only [ha]
  have he : order d * (3+1/(2*order d)) = 3*(d:ℝ)-5/2 := by
    field_simp
    unfold order
    ring
  refine ⟨ht,?_⟩
  apply lt_of_mul_lt_mul_left _ hq.le
  apply lt_of_mul_lt_mul_right _ hT
  rw [← mul_assoc,he]
  exact h.trans_le (by linarith only [mul_le_mul_of_nonneg_right hD hz.1])

def ActiveSlice (ν : Curve d) (t : ℝ) (n : ℕ) : Prop :=
  Regular (flowLog ν (regR n) (regS n) t) ∧
  (d:ℝ)+1 < sliceValue ν n t ∧
  1+1/(d:ℝ) < sliceCost ν n t ∧
  ∃ i, 1 < sourceTemperature ν n i ∧
    1+1/(d:ℝ) < (3+1/(2*order d))*loadAxis ν n t i ∧
    order d*(1+1/(d:ℝ))*sourceTemperature ν n i <
      (d:ℝ)*(3*sourceTemperature ν n i-5/2)*loadAxis ν n t i

theorem active_before (hv : MomentFlow ν) (ht : 0 < t)
    (h : (d:ℝ)+1 < ScaledD ν t) :
    ∃ x, 0 < x ∧ x ≤ t ∧ ∃ n, ActiveSlice ν x n := by
  obtain ⟨x,hx,hxt,n,hr,hv',hc⟩ := cost_witness hv ht zero_le_one h
  rw [one_pow] at hc
  obtain ⟨i,hi⟩ := active_axis hv hx n hr hc
  obtain ⟨hs,htr,_,_⟩ := physical_signed_source hv.dim hv hx.le n hr
  have hm := (Finset.single_le_sum (f := sourceTemperature ν n)
    (fun j _ => hs j) (Finset.mem_univ i)).trans_eq htr
  obtain ⟨hT,hZ⟩ := hot_load hv.dim (hs i) hm (load_range hv hx n i) hi
  exact ⟨x,hx,hxt,n,hr,hv',hc,i,hT,hZ,hi⟩

#print axioms hot_load
#print axioms active_before

end
end Landau.Sharp
