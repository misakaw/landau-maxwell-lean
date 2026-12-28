module
public import Sharp.SmallRate28
public import Sharp.AxisExcess28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Small

variable {ι : Type*} {l : Filter ι} {τ : ι → ℝ} {ρ : ι → Measure (Space d)}
  {e i : Fin d} {c : ℝ}

theorem hot_offer (hd : 2 ≤ d) (hc : 0 ≤ c) (h : Tendsto τ l (𝓝[>] 0))
    (he : Tendsto (fun n => diffusivity (ρ n) e/τ n) l (𝓝 c)) :
    Tendsto (fun n => τ n*axisOffer (ρ n) e (τ n) e) l
      (𝓝 (hotCost (relaxationRate d) c)) := by
  have hL := relaxationRate_pos hd
  have hh := charge_cont _ _ _ _ (by positivity : 2*relaxationRate d+4*c ≠ 0)
    (hot_variance hd h he) (hot_half hd h he) (hot_motion hd hc h he)
    (uniform_limit hd hc h he)
  refine hh.congr' ?_
  filter_upwards [h.eventually self_mem_nhdsWithin] with n hn
  simp only [axisOffer,upper]
  exact (hot_scale _ _ _ _ (show 0 < τ n from hn)).symm

theorem half_cost {L I : ℝ} (hL : 0 < L) :
    charge L (L/2) (L/4) I = 1/2 := by
  unfold charge
  rw [show L/4-(L/2)^2/L = 0 by field_simp; ring,Real.sqrt_zero,mul_zero,add_zero]
  field_simp

theorem cold_offer (hd : 2 ≤ d) (h : Tendsto τ l (𝓝[>] 0))
    (hi : Tendsto (fun n => diagonal (ρ n) i) l (𝓝 0)) (hne : i ≠ e) :
    Tendsto (fun n => τ n*axisOffer (ρ n) e (τ n) i) l (𝓝 (1/2)) := by
  have hh := charge_cont _ _ _ _ (relaxationRate_pos hd).ne' (cold_variance hd h hi)
    (cold_half h hi) (cold_motion h hi) (cold_unif hd h)
  rw [half_cost (relaxationRate_pos hd)] at hh
  refine hh.congr' ?_
  filter_upwards [h.eventually self_mem_nhdsWithin] with n hn
  simp only [axisOffer,upper,ite_eq_right hne]
  exact (cold_scale _ _ _ _ (show 0 < τ n from hn)).symm

theorem total_offer (hd : 2 ≤ d) (hs : ∀ᶠ n in l, Standard (ρ n))
    (hc : 0 ≤ c) (h : Tendsto τ l (𝓝[>] 0))
    (he : Tendsto (fun n => diffusivity (ρ n) e/τ n) l (𝓝 c)) :
    Tendsto (fun n => τ n * ∑ i, axisOffer (ρ n) e (τ n) i) l
      (𝓝 (hotCost (relaxationRate d) c + order d/2)) := by
  let u := hotCost (relaxationRate d) c
  have hh (i : Fin d) : Tendsto (fun n => τ n*axisOffer (ρ n) e (τ n) i) l
      (𝓝 ((if i = e then u-1/2 else 0)+1/2)) := by
    by_cases hi : i = e
    · subst i
      rw [ite_eq_left rfl,sub_add_cancel]
      exact hot_offer hd hc h he
    rw [ite_eq_right hi,zero_add]
    exact cold_offer hd h (cold_axis hd hs h he hi) hi
  have ht := tendsto_finsetSum Finset.univ (fun i _ => hh i)
  rw [Finset.sum_add_distrib,Finset.sum_ite_eq',ite_eq_left (Finset.mem_univ _),
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    show u-1/2+(d:ℝ)*(1/2) = u+order d/2 by unfold order; ring] at ht
  exact ht.congr' (Eventually.of_forall fun _ => (Finset.mul_sum _ _ _).symm)

theorem scale_slope :
    Tendsto (fun t : ℝ => (Real.exp (2*t)-1)/t) (𝓝[>] 0) (𝓝 2) := by
  apply Chord.first_limit (f := fun t => Real.exp (2*t)-1) (by simp)
  exact ((((hasDerivAt_id' (0:ℝ)).const_mul 2).exp).sub_const 1).congr_deriv (by simp)

theorem scaled_limit (hd : 2 ≤ d) (hs : ∀ᶠ n in l, Standard (ρ n))
    (hc : 0 ≤ c) (h : Tendsto τ l (𝓝[>] 0))
    (he : Tendsto (fun n => diffusivity (ρ n) e/τ n) l (𝓝 c)) :
    Tendsto (fun n => scaledOffer (ρ n) e (τ n)) l
      (𝓝 (order d+2*hotCost (relaxationRate d) c)) := by
  have hh := (scale_slope.comp h).mul (total_offer hd hs hc h he)
  rw [mul_add,mul_div_cancel₀ _ (show (2:ℝ) ≠ 0 by norm_num),add_comm] at hh
  refine hh.congr' ?_
  filter_upwards [h.eventually self_mem_nhdsWithin] with n hn
  have hp : 0 < τ n := hn
  simp only [Function.comp_def,scaledOffer,← mul_assoc,div_mul_cancel₀ _ hp.ne']

#print axioms hot_offer
#print axioms cold_offer
#print axioms scaled_limit

end Small

end
end Landau.Sharp
