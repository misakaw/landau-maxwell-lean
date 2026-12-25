module
public import Sharp.ThermalSource
public import Sharp.SourceSlice
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal
open Landau.Dynamics
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000


variable {d : ℕ} {ν : Curve d} {t a b : ℝ}

variable {δ : ℝ}

/-- Upper cost of the signed source after inserting a bound for the
individual translation Fisher informations. -/
def sourceBudget (d : ℕ) (δ t : ℝ) : ℝ :=
  ((d:ℝ)/order d)^2 * (thermalFactor d t * Real.exp (2*t)^2) *
    (3*scale t/(scale t+δ*Real.exp (-2*t)) - 5/2*(scale t)^2)


theorem source_from_axes (hv : MomentFlow ν) (ht : 0 < t) (n : ℕ)
    (hr : Regular (flowLog ν (regR n) (regS n) t))
    (hδ : 0 ≤ δ)
    (hi : ∀ i, scale t*(scale t+δ*Real.exp (-2*t)) *
      info (flowLog ν (regR n) (regS n) t) i ≤ 1) :
    let M := flowCoeff ν (regR n) (regS n)
    let U := flowLog ν (regR n) (regS n)
    2*(Real.exp (2*t)-1)*along M U t +
      (Real.exp (2*t)-1)^2*(along M U t+rate M U t/2) ≤ (d:ℝ)+sourceBudget d δ t := by
  dsimp only
  let U := flowLog ν (regR n) (regS n)
  let I := info (U t)
  let T := sourceTemperature ν n
  let q := order d
  let R := thermalFactor d t
  let s := scale t
  let b := scale t+δ*Real.exp (-2*t)
  let M := flowCoeff ν (regR n) (regS n)
  let Y := along M U t
  let P := rate M U t
  have hd := hv.dim
  have hd₀ : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hq : 0 < q := order_pos hd
  have hR : 0 < R := thermalFactor_pos _ _
  have hs : 0 < s := (scale_range ht).1
  have hb : 0 < b := add_pos_of_pos_of_nonneg hs (mul_nonneg hδ (Real.exp_pos _).le)
  have hx := hv.smoothed (b := t) (rescaling_reg n) (le_refl 0)
  have hw : t ∈ Icc (0:ℝ) t := right_mem_Icc.mpr ht.le
  have := hx.probability t hw
  obtain ⟨hT,htr,_,hp⟩ := physical_signed_source hd hv ht.le n hr
  have hz : (d:ℝ) ≤ ∑ i, I i := (reciprocal_trace (temp (U t)) hr.temp_pos
    (hx.trace t hw)).trans (Finset.sum_le_sum fun i _ => hr.info_lower i)
  have hTI : (∑ i, T i * I i) ≤ (d:ℝ)/(s*b) := by
    rw [le_div_iff₀ (mul_pos hs hb),Finset.sum_mul]
    refine le_trans (Finset.sum_le_sum (g := T) (fun i _ => ?_)) htr.le
    rw [mul_assoc,mul_comm (I i)]
    exact mul_le_of_le_one_right (hT i) (hi i)
  have hsum : (∑ i, (3*T i-5/2)*I i) ≤ 3*((d:ℝ)/(s*b))-5/2*d := by
    simp only [sub_mul,mul_assoc,Finset.sum_sub_distrib,← Finset.mul_sum]
    linarith only [hTI,hz]
  have hh : P/2+Y+Y^2/(d:ℝ) ≤
      ((d:ℝ)/q)*R/q*(3*((d:ℝ)/(s*b))-5/2*d) :=
    hp.trans (mul_le_mul_of_nonneg_left hsum (by positivity))
  have he : Real.exp (2*t)-1 = Real.exp (2*t)*s := by
    unfold s scale
    rw [mul_sub,mul_one,← Real.exp_add,neg_mul,add_neg_cancel,Real.exp_zero]
  have heq : sourceBudget d δ t = (Real.exp (2*t)-1)^2 *
      ((d:ℝ)/q*R/q*(3*((d:ℝ)/(s*b))-5/2*d)) := by
    change ((d:ℝ)/q)^2 * (R*Real.exp (2*t)^2) * (3*s/b - 5/2*s^2) = _
    rw [he]
    field_simp
  change 2*(Real.exp (2*t)-1)*Y + (Real.exp (2*t)-1)^2*(Y+P/2) ≤ _
  have hm := mul_le_mul_of_nonneg_left hh (sq_nonneg (Real.exp (2*t)-1))
  rw [← heq] at hm
  apply le_of_mul_le_mul_left _ hd₀
  have hw' := mul_le_mul_of_nonneg_left hm hd₀.le
  rw [mul_left_comm (d:ℝ),mul_add (d:ℝ),mul_div_cancel₀ _ hd₀.ne'] at hw'
  linarith only [hw',sq_nonneg ((Real.exp (2*t)-1)*Y-d)]

#print axioms source_from_axes

end
end Landau.Sharp
