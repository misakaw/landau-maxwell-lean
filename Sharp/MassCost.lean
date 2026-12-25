module
public import Sharp.PhysicalProfile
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


/-- The signed weight can be charged to the temperature trace, extracting
the full constant term at a hottest direction. No positivity of the
individual signed weights is required. -/
theorem mass_cost (hd : 2 ≤ d) {T I : Fin d → ℝ} (hT : ∀ i, 0 ≤ T i)
    (htr : ∑ i, T i = (d:ℝ)) (hi : ∀ i, 0 ≤ I i)
    {K : ℝ} (hk : 0 ≤ K) (hc : ∀ i, K*I i ≤ 1) :
    K * (∑ i, (3*T i-5/2)*I i) ≤ 3*(d:ℝ)-5/2 := by
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hp : (0:ℝ) < d := by linarith
  have hpos : 0 ≤ 3-5/(2*(d:ℝ)) := by field_simp; linarith
  rw [Finset.mul_sum]
  apply le_trans (b := ∑ i, (3-5/(2*(d:ℝ)))*T i)
  · refine Finset.sum_le_sum fun i _ => ?_
    have hTi : T i ≤ (d:ℝ) := (Finset.single_le_sum (f := T) (fun j _ => hT j)
      (Finset.mem_univ i)).trans_eq htr
    have hw : 3*T i-5/2 ≤ (3-5/(2*(d:ℝ)))*T i := by field_simp;linarith
    rw [mul_left_comm]
    exact (mul_le_mul_of_nonneg_right hw (mul_nonneg hk (hi i))).trans
      (mul_le_of_le_one_right (mul_nonneg hpos (hT i)) (hc i))
  rw [← Finset.mul_sum,htr]
  exact le_of_eq (by field_simp)

/-- Keep the whole square in the production variable. -/
theorem square_cost {D q E Y P V : ℝ} (hD : 0 < D) (hq : 0 < q)
    (he : q = D-1)
    (h : E^2*(P/2+Y+Y^2/D) ≤ (3*D-5/2)/q)
    (hv : V = E*Y-D) :
    2*E*Y + E^2*(Y+P/2) + V^2/D ≤ D+(3+1/(2*q)) := by
  have ha : (3*D-5/2)/q = 3+1/(2*q) := by field_simp;linarith
  rw [ha] at h
  rw [hv]
  linarith only [h,show 2*E*Y + E^2*(Y+P/2) + (E*Y-D)^2/D =
    D + E^2*(P/2+Y+Y^2/D) by field_simp;ring]

/-- An estimate uniform in the initial distribution. The hypotheses
on the coordinates are used only on the indicated regular slice. -/
theorem slice_cost (hv : MomentFlow ν) (ht : 0 < t) (n : ℕ)
    (hr : Regular (flowLog ν (regR n) (regS n) t))
    (hi : ∀ i, ((d:ℝ)/order d)*(thermalFactor d t * Real.exp (2*t)^2) *
       scale t^2 * info (flowLog ν (regR n) (regS n) t) i ≤ 1) :
    let M := flowCoeff ν (regR n) (regS n)
    let U := flowLog ν (regR n) (regS n)
    let Y := along M U t
    2*(Real.exp (2*t)-1)*Y + (Real.exp (2*t)-1)^2*(Y+rate M U t/2)
       + ((Real.exp (2*t)-1)*Y-(d:ℝ))^2/(d:ℝ) ≤ (d:ℝ)+(3+1/(2*order d)) := by
  dsimp only
  let q := order d
  let R := thermalFactor d t
  let E := Real.exp (2*t)-1
  let T := sourceTemperature ν n
  let I := info (flowLog ν (regR n) (regS n) t)
  let W := ∑ i, (3*T i-5/2)*I i
  let K := ((d:ℝ)/q)*(R * Real.exp (2*t)^2)*scale t^2
  have hd := hv.dim
  have hq : 0 < q := order_pos hd
  have hp : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hR : 0 < R := thermalFactor_pos _ _
  obtain ⟨hT,htr,_,hs⟩ := physical_signed_source hd hv ht.le n hr
  have hk : 0 ≤ K := by unfold K; positivity
  have hc : K*W ≤ 3*(d:ℝ)-5/2 := mass_cost hd hT htr (fun i => energy_nonneg _ _) hk hi
  have he : E = Real.exp (2*t)*scale t := by
    unfold E scale
    rw [mul_sub,mul_one,← Real.exp_add,neg_mul,add_neg_cancel,Real.exp_zero]
  have hw : E^2 * ((d:ℝ)/q * R/q*W) = K*W/q := by rw [he];unfold K;ring
  apply square_cost hp hq rfl _ rfl
  exact (mul_le_mul_of_nonneg_left hs (sq_nonneg E)).trans
    (hw.le.trans (div_le_div_of_nonneg_right hc hq.le))

#print axioms mass_cost
#print axioms slice_cost

end
end Landau.Sharp
