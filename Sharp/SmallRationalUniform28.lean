module
public import Sharp.SmallRationalLimit28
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

theorem tuned_total (hd : 2 ≤ d) (hs : ∀ᶠ n in l, Standard (ρ n))
    (hc : 0 ≤ c) (h : Tendsto τ l (𝓝[>] 0))
    (he : Tendsto (fun n => diffusivity (ρ n) e/τ n) l (𝓝 c)) :
    Tendsto (fun n => τ n * ∑ i, tunedAxis (ρ n) e (τ n) i) l
      (𝓝 (rationalCost (relaxationRate d) c + order d/2)) := by
  let u := rationalCost (relaxationRate d) c
  have hh (i : Fin d) : Tendsto (fun n => τ n*tunedAxis (ρ n) e (τ n) i) l
      (𝓝 ((if i = e then u-1/2 else 0)+1/2)) := by
    by_cases hi : i = e
    · subst i
      rw [ite_eq_left rfl,sub_add_cancel]
      exact tuned_hot_limit hd hc h he
    rw [ite_eq_right hi,zero_add]
    simp only [tunedAxis,ite_eq_right hi]
    exact cold_offer hd h (cold_axis hd hs h he hi) hi
  have ht := tendsto_finsetSum Finset.univ (fun i _ => hh i)
  rw [Finset.sum_add_distrib,Finset.sum_ite_eq',ite_eq_left (Finset.mem_univ _),
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    show u-1/2+(d:ℝ)*(1/2) = u+order d/2 by unfold order; ring] at ht
  exact ht.congr' (Eventually.of_forall fun _ => (Finset.mul_sum _ _ _).symm)

theorem tuned_limit (hd : 2 ≤ d) (hs : ∀ᶠ n in l, Standard (ρ n))
    (hc : 0 ≤ c) (h : Tendsto τ l (𝓝[>] 0))
    (he : Tendsto (fun n => diffusivity (ρ n) e/τ n) l (𝓝 c)) :
    Tendsto (fun n => tunedOffer (ρ n) e (τ n)) l
      (𝓝 (order d+curveCap (c/relaxationRate d))) := by
  have hh := (scale_slope.comp h).mul (tuned_total hd hs hc h he)
  rw [mul_add,mul_div_cancel₀ _ (show (2:ℝ) ≠ 0 by norm_num),add_comm,
    rational_formula (relaxationRate_pos hd) hc] at hh
  refine hh.congr' ?_
  filter_upwards [h.eventually self_mem_nhdsWithin] with n hn
  have hp : 0 < τ n := hn
  simp only [Function.comp_def,tunedOffer,← mul_assoc,div_mul_cancel₀ _ hp.ne']

variable {B : ℝ} {K : Set ℝ}

theorem uniform_tuned (hd : 2 ≤ d) (hK : IsCompact K)
    (hb : ∀ c ∈ K, 0 ≤ c ∧ order d + curveCap (c/relaxationRate d) < B) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i : Fin d, ∀ ρ : Measure (Space d), Standard ρ →
      diffusivity ρ i/t ∈ K → tunedOffer ρ i t < B := by
  rw [eventually_all]
  intro i
  by_contra hh
  have hf : ∃ᶠ t in 𝓝[>] (0:ℝ), ∃ ρ : Measure (Space d), Standard ρ ∧
      diffusivity ρ i/t ∈ K ∧ B ≤ tunedOffer ρ i t := by
    simp only [Filter.Frequently,not_exists,not_and,not_le]
    exact hh
  obtain ⟨τ,hτ,hv⟩ := exists_seq_forall_of_frequently hf
  choose ρ hs he ho using hv
  obtain ⟨c,hc,φ,hφ,hl⟩ := hK.tendsto_subseq
    (x := fun n => diffusivity (ρ n) i/τ n) he
  have hh' := tuned_limit hd (ρ := ρ ∘ φ) (e := i)
    (Eventually.of_forall fun n => hs (φ n)) (hb c hc).1 (hτ.comp hφ.tendsto_atTop) hl
  obtain ⟨n,hn⟩ := (hh'.eventually (gt_mem_nhds (hb c hc).2)).exists
  exact (ho (φ n)).not_gt hn

theorem uniform_eighth (hd : 2 ≤ d) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i : Fin d, ∀ ρ : Measure (Space d), Standard ρ →
      diffusivity ρ i/t ∈ Icc 0 (relaxationRate d/2) →
        tunedOffer ρ i t < (d:ℝ)+1+1/8 := by
  refine uniform_tuned hd isCompact_Icc (fun c hc => ⟨hc.1,?_⟩)
  have h := curveCap_le (div_nonneg hc.1 (relaxationRate_pos hd).le)
  unfold order
  linarith only [h]

theorem uniform_outside (hd : 2 ≤ d) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i : Fin d, ∀ ρ : Measure (Space d), Standard ρ →
      diffusivity ρ i/t ∈ Icc (7/25 * relaxationRate d) (relaxationRate d/2) →
        tunedOffer ρ i t < (d:ℝ)+1 := by
  have hl := relaxationRate_pos hd
  refine uniform_tuned hd isCompact_Icc (fun c hc => ⟨le_trans (by positivity) hc.1,?_⟩)
  have h := curveCap_outside ((le_div_iff₀ hl).mpr hc.1)
  unfold order
  linarith only [h]

#print axioms tuned_limit
#print axioms uniform_eighth
#print axioms uniform_outside

end Small

end
end Landau.Sharp
