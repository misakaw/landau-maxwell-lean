module
public import Sharp.TangentTicks28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Tangent

open ProbabilityTheory Landau.Velocity.Atom
open scoped NNReal

variable {q : ℕ} {j : Fin (q+1)} {v x : Space (q+1)} {c θ : ℝ}


def rect (f : ℝ → ℝ) (n : ℕ) := ∑ k ∈ Finset.range (n+1), delta n * f (tick n k)

theorem tick_mem {k n : ℕ} (hk : k ≤ n+1) : tick n k ∈ Icc (0:ℝ) 1 :=
  ⟨tick_nonneg n k,(tick_mono n hk).trans_eq (tick_end n)⟩

theorem rect_error {f : ℝ → ℝ} (hf : Continuous f) {δ ε : ℝ}
    (h : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, dist x y < δ → dist (f x) (f y) < ε)
    {n k : ℕ} (hn : delta n < δ) (hk : k < n+1) :
    ‖delta n * f (tick n k) - (∫ t in tick n k..tick n (k+1), f t)‖ ≤ ε * delta n := by
  have hinc : tick n k ≤ tick n (k+1) := tick_mono n (Nat.le_succ _)
  have hle : ∀ t ∈ Ι (tick n k) (tick n (k+1)), ‖f (tick n k) - f t‖ ≤ ε := by
    intro t ht
    rw [uIoc_of_le hinc] at ht
    have hi : t ∈ Icc (0:ℝ) 1 :=
      ⟨(tick_nonneg n k).trans ht.1.le,ht.2.trans (tick_mem hk).2⟩
    have hd : dist (tick n k) t < δ := by
      rw [dist_comm,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr ht.1.le)]
      exact (sub_le_sub_right ht.2 _).trans_lt ((tick_gap n k).trans_lt hn)
    rw [← dist_eq_norm_sub]
    exact (h _ (tick_mem hk.le) _ hi hd).le
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun t => f (tick n k) - f t) hle
  rwa [intervalIntegral.integral_sub intervalIntegrable_const (hf.intervalIntegrable _ _),
    intervalIntegral.integral_const,tick_gap,smul_eq_mul,abs_of_pos (delta_pos n)] at hb

theorem rect_limit {f : ℝ → ℝ} (hf : Continuous f) :
    Tendsto (rect f) atTop (𝓝 (∫ t in (0:ℝ)..1, f t)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hu := (isCompact_Icc (a := (0:ℝ)) (b := 1)).uniformContinuousOn_of_continuous
    hf.continuousOn
  obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuousOn_iff.mp hu (ε/2) (by positivity)
  filter_upwards [delta_limit.eventually (gt_mem_nhds hδ)] with n hn
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (a := tick n) (μ := volume)
    (n := n+1) (fun _ _ => hf.intervalIntegrable _ _)
  rw [tick_zero,tick_end] at hsum
  rw [dist_eq_norm_sub,rect,← hsum,← Finset.sum_sub_distrib]
  refine lt_of_le_of_lt ((_root_.norm_sum_le _ _).trans (Finset.sum_le_sum
    (fun k hk => rect_error hf h hn (Finset.mem_range.mp hk)))) ?_
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_left_comm,
    show ((n+1:ℕ):ℝ) * delta n = 1 from tick_end n,mul_one]
  exact half_lt_self hε

end Tangent

end
end Landau.Sharp
