module
public import Sharp.SmallOfferLimit28
public import Mathlib.Topology.Sequences
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Small

variable {B : ℝ} {K : Set ℝ} {e : Fin d}

/-- The label law can vary freely with time. Only the rescaled least
diffusivity is required to range over a compact set. -/
theorem uniform_offer (hd : 2 ≤ d) (hK : IsCompact K)
    (hb : ∀ c ∈ K, 0 ≤ c ∧ order d + 2*hotCost (relaxationRate d) c < B) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i : Fin d, ∀ ρ : Measure (Space d), Standard ρ →
      diffusivity ρ i/t ∈ K → scaledOffer ρ i t < B := by
  rw [eventually_all]
  intro i
  by_contra hh
  have hf : ∃ᶠ t in 𝓝[>] (0:ℝ), ∃ ρ : Measure (Space d), Standard ρ ∧
      diffusivity ρ i/t ∈ K ∧ B ≤ scaledOffer ρ i t := by
    simp only [Filter.Frequently,not_exists,not_and,not_le]
    exact hh
  obtain ⟨τ,hτ,hv⟩ := exists_seq_forall_of_frequently hf
  choose ρ hs he ho using hv
  obtain ⟨c,hc,φ,hφ,hl⟩ := hK.tendsto_subseq
    (x := fun n => diffusivity (ρ n) i/τ n) he
  have hh' := scaled_limit hd (ρ := ρ ∘ φ) (e := i)
    (Eventually.of_forall fun n => hs (φ n)) (hb c hc).1 (hτ.comp hφ.tendsto_atTop) hl
  obtain ⟨n,hn⟩ := (hh'.eventually (gt_mem_nhds (hb c hc).2)).exists
  exact (ho (φ n)).not_gt hn

theorem ramp_ratio (hd : 2 ≤ d) (ht : 0 < t) (hr : diffusivity μ e < rampWidth d t)
    (he : MinDiffusion μ (diffusivity μ e)) :
    diffusivity μ e/t ∈ Icc 0 (relaxationRate d/2) := by
  have hq := order_pos hd
  have ht' : scale t ≤ 2*t := by
    unfold scale
    linarith only [Real.add_one_le_exp (-2*t)]
  refine ⟨div_nonneg he.1 ht.le,(div_le_iff₀ ht).mpr ?_⟩
  refine hr.le.trans ?_
  unfold rampWidth relaxationRate
  exact (mul_le_mul_of_nonneg_left ht' (by positivity : 0 ≤ (d:ℝ)/order d)).trans_eq
    (by ring)

#print axioms uniform_offer
#print axioms ramp_ratio

end Small

end
end Landau.Sharp
