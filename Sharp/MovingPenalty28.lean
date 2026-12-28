module
public import Sharp.MovingIncrement28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Moving

open Landau.Velocity.Atom

variable {j i k : Fin d} {v w : Space d}


variable {ε γ C M θ : ℝ}

def size (μ : Measure (Space d)) := ∫ x, weight x ∂μ

theorem size_nonneg (μ : Measure (Space d)) : 0 ≤ size μ :=
  integral_nonneg fun x => (weight_pos x).le

theorem bound_H (hd : 2 ≤ d) (hγ : 0 < γ) :
    ∃ K : ℝ, ∀ σ : Measure (Space d), Good σ → Integrable weight σ →
      |H σ| ≤ K + γ * size σ := by
  obtain ⟨p,L,hp,_,hL⟩ := BVBound.uniform_power hd 3
  refine ⟨labelTailEntropyConstant (d := d) p L γ,?_⟩
  rintro σ ⟨f,he,hf⟩ hi
  have hm := moment_of_weight hf.toDensity he hi (show (∫ x, weight x ∂σ) ≤ size σ from le_rfl)
  rw [H_eq hf.toDensity he]
  exact (entropy_control hm (hL f hf)).label_tail_entropy_bound hp.symm.lt hγ

variable {ι : Type*} [Fintype ι] {A : Cloud ι d}

/-- Extract a strict violation after charging every label a nonnegative
penalty whose weighted mean is bounded. -/
theorem extract_penalty (A : Cloud ι d) {P F : ι → ℝ} (hγ : 0 < γ)
    (hb : (∑ k, A.p k * P k) ≤ M) (hx : ε + γ*M < ∑ k, A.p k * F k) :
    ∃ k, ε + γ * P k < F k := by
  by_contra! hn
  apply hx.not_ge
  calc
    _ ≤ ∑ k, A.p k * (ε + γ * P k) := Finset.sum_le_sum fun k _ =>
      mul_le_mul_of_nonneg_left (hn k) (A.positive k).le
    _ = ε + γ*(∑ k, A.p k * P k) := by
      simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,A.total,one_mul,
        mul_left_comm (A.p _) γ,← Finset.mul_sum]
    _ ≤ ε + γ*M := add_le_add le_rfl (mul_le_mul_of_nonneg_left hb hγ.le)

variable [NeZero d]

def penalty (A : Cloud ι d) (j : Fin d) (θ t : ℝ) (k : ι) :=
  r2 (label j t (A.z k)) + size (component A j k (θ*t)) + size (component A j k t)

theorem component_integrable (A : Cloud ι d) (j : Fin d) (k : ι) (t : ℝ) :
    Integrable weight (component A j k t) := by
  obtain ⟨_,h⟩ := (affine j t (label j t (A.z k)) (data j t A.start)).controlled 1 zero_le_one
  exact h.terminal_moment.1

theorem penalty_nonneg (A : Cloud ι d) (j : Fin d) (θ t : ℝ) (k : ι) :
    0 ≤ penalty A j θ t k :=
  add_nonneg (add_nonneg (r2_nonneg _) (size_nonneg _)) (size_nonneg _)

/-- A uniformly bounded label can witness any positive excess in the
weighted average. There is no lower bound on the smallest label mass. -/
theorem select_bounded (hd : 2 ≤ d) (hε : 0 < ε) (hM : 0 < M) :
    ∃ R : ℝ, ∀ {κ : Type} [Fintype κ] (D : Cloud κ d) (j : Fin d) (θ t : ℝ),
      Standard D.start → 0 < t → 0 < θ → 1/2 ≤ thermalFactor d t →
      1/2 ≤ thermalFactor d (θ*t) → MinDiffusion D.start (diffusivity D.start j) →
      (∑ k, D.p k * penalty D j θ t k) ≤ M →
      ε < (∑ k, D.p k * excess (tagFlow D k) θ t) →
      ∃ k, r2 (label j t (D.z k)) ≤ R ∧ ε/2 < excess (tagFlow D k) θ t := by
  let g := ε/2/M
  have hg : 0 < g := by unfold g; positivity
  obtain ⟨K,hK⟩ := bound_H hd hg
  refine ⟨2*K/g,?_⟩
  intro κ _ D j θ t hs ht hθ hR hR' hδ hb hx
  have he : ε/2 + g*M = ε := by unfold g; rw [div_mul_cancel₀ _ hM.ne',add_halves]
  obtain ⟨k,hk⟩ := extract_penalty D hg hb (he.trans_lt hx :
    ε/2 + g*M < ∑ k, D.p k * excess (tagFlow D k) θ t)
  refine ⟨k,?_,(le_add_of_nonneg_right (mul_nonneg hg.le
    (penalty_nonneg _ _ _ _ _))).trans_lt hk⟩
  have h₁ := (abs_le.mp (hK _ (component_control hd hs ht hR hδ k).1
    (component_integrable D j k t))).1
  have h₂ := (abs_le.mp (hK _ (component_control hd hs (mul_pos hθ ht) hR' hδ k).1
    (component_integrable D j k (θ*t)))).2
  rw [increment_identity hd hs ht hθ hR hR' hδ k] at hk
  unfold penalty at hk
  rw [le_div_iff₀ hg]
  linarith only [hk,h₁,h₂,hε]

#print axioms select_bounded

end Moving

end
end Landau.Sharp
