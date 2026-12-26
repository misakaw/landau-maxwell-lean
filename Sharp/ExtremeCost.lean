module
public import Sharp.ColdLine
public import Sharp.ClockCold
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7000000

open Landau.Dynamics Landau.Velocity.Walk


theorem extreme_cost {d : ℕ} {ν : Curve d} {t : ℝ} (hv : MomentFlow ν) (ht : 0 < t)
    (n : ℕ) (hr : Regular (flowLog ν (regR n) (regS n) t)) :
    sliceCost ν n t ≤ heatRatio d t * scale t^2 *
      ((3+1/(2*order d))/fisherClock d t - 5/2/(1-thermalFactor d t)) := by
  let R := thermalFactor d t
  let f := fisherClock d t
  let T := sourceTemperature ν n
  let I := fun i => info (flowLog ν (regR n) (regS n) t) i
  let K := heatRatio d t * scale t^2
  let b := ((3*(d:ℝ)-5/2)/f+5/2/(1-R))/(d:ℝ)
  have hd := hv.dim
  have hq := order_pos hd
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hd₀ : (0:ℝ) < d := by linarith
  have hs := scale_range ht
  have hk : 0 < K := mul_pos (heatRatio_pos hd _) (sq_pos_of_pos hs.1)
  have hf : 0 < f := hk.trans_le (damped_clock hd ht.le)
  have hr₀ : 0 ≤ R := (thermalFactor_pos _ _).le
  have hr₁ : R < 1 := thermal_strict hd ht
  have hu : Real.exp (-2*t) ∈ Icc (0:ℝ) 1 :=
    ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (by linarith)⟩
  have hw := clock_cold hd ht
  have he : f ≤ 1-R := hw.trans (mul_le_of_le_one_left (sub_nonneg.mpr hr₁.le) hs.2.le)
  have ha := cold_slope hd' hr₀ hr₁ hu (thermalFactor_le_sq hd t ht.le) hf hw
  obtain ⟨hT,htr,hi,_⟩ := physical_signed_source hd hv ht.le n hr
  have hb (i : Fin d) : (3*T i-5/2)*I i ≤ T i*b-5/2/(1-R) := by
    apply cold_line hd' hr₀ hr₁ hf he ha (hT i) _ (hi i)
    · have h := physical_clock hv ht.le (min_zero hv) (rescaling_reg n) i
      rw [bandClock,sub_zero,one_mul,zero_mul,add_zero] at h
      exact h
    · exact (Finset.single_le_sum (s := Finset.univ) (f := T) (fun j _ => hT j)
        (Finset.mem_univ i)).trans_eq htr
  have hh : ∑ i, (3*T i-5/2)*I i ≤ (d:ℝ)*b-(d:ℝ)*(5/2/(1-R)) := by
    have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hb i)
    rw [Finset.sum_sub_distrib,← Finset.sum_mul,show ∑ i, T i = (d:ℝ) from htr,
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
    exact h
  apply le_of_mul_le_mul_left _ hq
  apply (signed_load hv ht n hr).trans
  have hid : (d:ℝ)*b = (3*(d:ℝ)-5/2)/f+5/2/(1-R) := by
    unfold b
    field_simp
  rw [hid] at hh
  have he' : 3*(d:ℝ)-5/2 = order d*(3+1/(2*order d)) := by
    field_simp
    unfold order
    ring
  calc
    _ = K*∑ i, (3*T i-5/2)*I i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      change (3*T i-5/2)*(K*I i) = K*((3*T i-5/2)*I i)
      ring
    _ ≤ _ := by
      apply (mul_le_mul_of_nonneg_left hh hk.le).trans
      rw [he']
      change K*(order d*(3+1/(2*order d))/f+5/2/(1-R)-
        (d:ℝ)*(5/2/(1-R))) ≤ order d*(K*((3+1/(2*order d))/f-5/2/(1-R)))
      exact le_of_eq (by unfold order;ring)

end
end Landau.Sharp
