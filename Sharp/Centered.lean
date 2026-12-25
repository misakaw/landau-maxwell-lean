module
public import Sharp.Remaining
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal
open Landau.Dynamics
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000


variable {d : ℕ} {u : Space d → ℝ} {r b : ℝ}

/-- Subtracting the equilibrium level before estimating the source avoids
charging the full thermal trace. No directional upper bound is used. -/
theorem centered_source [IsProbabilityMeasure (law u)] (hd : 2 ≤ d) (h : Regular u)
    (ht : ∑ i, temp u i = (d:ℝ)) (hm : ∀ i, 1-r ≤ diffusion u i) :
    (∑ i, (1-diffusion u i)*info u i) ≤ r * ((∑ i, info u i) - (d:ℝ)) := by
  have hq := order_pos hd
  have hl (i : Fin d) : 1+order d*(diffusion u i-1) ≤ info u i := by
    apply le_trans _ (h.info_lower i)
    rw [le_div_iff₀ (h.temp_pos i),Regular.temp_eq hd u i]
    unfold order
    linarith only [sq_nonneg (((d:ℝ)-1)*(diffusion u i-1))]
  have ha (i : Fin d) :
      (1-diffusion u i)*info u i ≤ r*info u i-r -
        ((1+order d*r)*diffusion u i-(1+order d*r)) := by
    have hw := mul_nonneg (sub_nonneg.mpr (hm i)) (sub_nonneg.mpr (hl i))
    linarith only [hw,mul_nonneg hq.le (sq_nonneg (diffusion u i-1))]
  have hb := Finset.sum_le_sum (s := Finset.univ) fun i _ => ha i
  simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,← Finset.mul_sum,Regular.diffusion_sum hd ht] at hb
  linarith only [hb]

theorem centered_trace [IsProbabilityMeasure (law u)] (hd : 2 ≤ d) (h : Regular u)
    (ht : ∑ i, temp u i = (d:ℝ)) (hm : ∀ i, 1-r ≤ diffusion u i) :
    (1-r)*((∑ i, info u i)-(d:ℝ)) ≤ production u (diffusion u) (order d) := by
  have he := centered_source hd h ht hm
  simp only [sub_mul,one_mul,Finset.sum_sub_distrib] at he
  unfold production fisher
  linarith only [he,div_nonneg (rotation_nonneg (u := u)) (order_pos hd).le]

#print axioms centered_source
#print axioms centered_trace

end
end Landau.Sharp
