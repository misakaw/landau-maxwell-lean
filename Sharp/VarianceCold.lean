module
public import Sharp.ColdTrace
public import Sharp.ColdCost

@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

theorem cold_trace_variance {d : ℕ} (hd : 2 ≤ d) {T I : Fin d → ℝ}
    (hT : ∀ i, 0 ≤ T i) (htr : ∑ i, T i = (d:ℝ))
    {R : ℝ} (hr : 0 ≤ R) (hr' : R < 1)
    (hi : ∀ i, 1/(1-R+R*T i) ≤ I i) :
    order d + R*((∑ i, (T i - 1)^2)/(d:ℝ)) ≤
      ∑ i, (1-T i/(d:ℝ))*I i := by
  have hdpos : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hsumx : ∑ i, (T i - 1) = 0 := by
    rw [Finset.sum_sub_distrib, htr]
    simp
  have hTle (i : Fin d) : T i ≤ (d:ℝ) := by
    have := Finset.single_le_sum (s := Finset.univ) (f := T)
      (fun j hj => hT j) (Finset.mem_univ i)
    simpa [htr] using this
  have hweight (i : Fin d) : 0 ≤ 1 - T i/(d:ℝ) := by
    rw [sub_nonneg]
    exact (div_le_one hdpos).2 (hTle i)
  have hrecip (i : Fin d) : 1-R*(T i-1) ≤ 1/(1-R+R*T i) := by
    have hden : 1-R+R*T i = 1+R*(T i-1) := by ring
    have hdenpos : 0 < 1-R+R*T i := by
      have hbase : 0 < 1-R := sub_pos.mpr hr'
      nlinarith [mul_nonneg hr (hT i)]
    rw [hden]
    have hdenpos' : 0 < 1+R*(T i-1) := by rw [← hden]; exact hdenpos
    have hEq : 1/(1+R*(T i-1)) - (1-R*(T i-1)) =
        (R*(T i-1))^2 / (1+R*(T i-1)) := by
      field_simp [hdenpos'.ne']
      ring
    rw [← sub_nonneg, hEq]
    positivity
  have hsumWeight : (∑ i, (1-T i/(d:ℝ))) = order d := by
    calc
      (∑ i, (1-T i/(d:ℝ))) = (∑ i, (1:ℝ)) - (∑ i, T i)/(d:ℝ) := by
        rw [Finset.sum_sub_distrib]
        simp_rw [div_eq_mul_inv]
        rw [← Finset.sum_mul]
      _ = order d := by simp [htr, order, (ne_of_gt hdpos)]
  have hcross : (∑ i, (1-T i/(d:ℝ))*(T i-1)) =
      -((∑ i, (T i-1)^2)/(d:ℝ)) := by
    have hpoint (i : Fin d) :
        (1-T i/(d:ℝ))*(T i-1) =
          (((d:ℝ)-1)*(T i-1) - (T i-1)^2)/(d:ℝ) := by
      field_simp [hdpos.ne']
      ring
    calc
      (∑ i, (1-T i/(d:ℝ))*(T i-1)) =
          ∑ i, ((((d:ℝ)-1)*(T i-1) - (T i-1)^2)/(d:ℝ)) := by
            apply Finset.sum_congr rfl
            intro i hi
            exact hpoint i
      _ = (((d:ℝ)-1)*(∑ i, (T i-1)) - ∑ i, (T i-1)^2)/(d:ℝ) := by
            simp_rw [div_eq_mul_inv]
            rw [← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ = -((∑ i, (T i-1)^2)/(d:ℝ)) := by rw [hsumx]; ring
  have hmodel : (∑ i, (1-T i/(d:ℝ))*(1-R*(T i-1))) =
      order d + R*((∑ i, (T i-1)^2)/(d:ℝ)) := by
    calc
      (∑ i, (1-T i/(d:ℝ))*(1-R*(T i-1))) =
          (∑ i, (1-T i/(d:ℝ))) - R*(∑ i, (1-T i/(d:ℝ))*(T i-1)) := by
            calc
              _ = ∑ i, ((1-T i/(d:ℝ)) - R*((1-T i/(d:ℝ))*(T i-1))) := by
                apply Finset.sum_congr rfl
                intro i hi
                ring
              _ = _ := by rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ = order d + R*((∑ i, (T i-1)^2)/(d:ℝ)) := by
            rw [hsumWeight, hcross]
            ring
  have hI (i : Fin d) :
      (1-T i/(d:ℝ))*(1-R*(T i-1)) ≤ (1-T i/(d:ℝ))*I i :=
    mul_le_mul_of_nonneg_left (hrecip i |>.trans (hi i)) (hweight i)
  have hsumI : (∑ i, (1-T i/(d:ℝ))*(1-R*(T i-1)) ≤
      ∑ i, (1-T i/(d:ℝ))*I i) :=
    Finset.sum_le_sum fun i hi => hI i
  rw [← hmodel]
  exact hsumI

theorem variance_cold {d : ℕ} (hd : 2 ≤ d) {T I : Fin d → ℝ}
    (hT : ∀ i, 0 ≤ T i) (htr : ∑ i, T i = (d:ℝ))
    {R : ℝ} (hr : 0 ≤ R) (hr' : R < 1)
    (hi : ∀ i, 1/(1-R+R*T i) ≤ I i)
    {K B : ℝ} (hk : 0 ≤ K) (hc : ∀ i, K*I i ≤ B) :
    (∑ i, (3*T i-5/2)*(K*I i)) ≤
      (3*(d:ℝ)-5/2)*B -
        (5/2)*K*(order d+R*((∑ i, (T i - 1)^2)/(d:ℝ))) := by
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hp : (0:ℝ) < d := by linarith
  have hpos : 0 ≤ 3-5/(2*(d:ℝ)) := by field_simp; linarith
  have hl := cold_trace_variance hd hT htr hr hr' hi
  have hiSum : ∑ i, T i * (K*I i) ≤ (d:ℝ)*B := by
    refine (Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (hc i) (hT i)).trans ?_
    rw [← Finset.sum_mul,htr]
  have he : (∑ i, (3*T i-5/2)*(K*I i)) =
      (3-5/(2*(d:ℝ))) * ∑ i, T i*(K*I i) -
        (5/2)*K*(∑ i, (1-T i/(d:ℝ))*I i) := by
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [he]
  refine sub_le_sub ?_ (mul_le_mul_of_nonneg_left hl (by positivity))
  exact (mul_le_mul_of_nonneg_left hiSum hpos).trans_eq (by field_simp)

end
end Landau.Sharp
