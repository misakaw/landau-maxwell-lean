module
public import Sharp.TagContinuous
public import Sharp.FisherClock
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}


variable {δ : ℝ} {M : ℝ → Fin d → ℝ}

theorem tag_width_pos (hd : 2 ≤ d) (hδ : 0 ≤ δ) (h₁ : δ ≤ 1)
    (ht : 0 < t) : 0 < bandClock d δ t := by
  have hu : 0 < scale t := by
    unfold scale
    exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  exact lt_of_lt_of_le (mul_pos hu (add_pos_of_pos_of_nonneg hu
    (mul_nonneg hδ (Real.exp_pos _).le))) (bandClock_lower hd hδ h₁ ht.le)

theorem tag_mix_trace [IsProbabilityMeasure μ] (h : SecondMoments μ) (hb : 0 < b) :
    (∫ x, r2 x ∂law (logMix μ 1 b)) = (∫ x, r2 x ∂μ) + d*b := by
  have hh := Mean.univ fun i => h.mixed_second i 1 hb
  rw [h.total.value]
  simpa only [one_pow,one_mul,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,r2] using hh.value

/-- A time dependent smoothing of a branch, including a possibly
singular starting point. -/
def tagSmoothed (ν : Curve d) (c : ℝ → ℝ) : Curve d :=
  fun t => if 0 < t then law (logMix (ν t) 1 (c t)) else ν 0

variable {c : ℝ → ℝ}

theorem tag_smoothed_cont (h : LinearLaw M ν)
    (hc : Continuous c) (hz : c 0 = 0) (hp : ∀ s, 0 < s → 0 < c s)
    {φ : Space d → ℝ} (hφ : Continuous φ) (hk : HasCompactSupport φ) :
    ContinuousOn (fun t => pairing (tagSmoothed ν c t) φ) (Ici 0) := by
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuous hφ
  let f := BoundedContinuousFunction.ofNormedAddCommGroup φ hφ C hC
  refine (tag_gauss_cont h hc f hk).congr ?_
  intro t ht
  change pairing (tagSmoothed ν c t) φ = _
  have := h.prob t ht
  rcases lt_or_eq_of_le (show 0 ≤ t from ht) with hu|hu
  · rw [tagSmoothed,ite_eq_left hu,pairing]
    have hx := pushTest_pair (μ := ν t) f 1 (hp t hu)
    rw [← densityOf_logMix _ (hp t hu)] at hx
    exact hx
  · subst t
    change pairing (tagSmoothed ν c 0) φ = (∫ z, pushTest f 1 (c 0) z ∂(ν 0).prod volume)
    rw [tagSmoothed,ite_eq_right (lt_irrefl _),hz,pushTest_zero]
    rfl

theorem tag_smoothed_bounded (h : LinearLaw M ν)
    (hc : Continuous c) (hp : ∀ s, 0 < s → 0 < c s) (hb : 0 ≤ b) :
    ∃ C : ℝ, ∀ t ∈ Icc 0 b, (∫ x, r2 x ∂tagSmoothed ν c t) ≤ C := by
  obtain ⟨K,hK⟩ := h.bounded b hb
  obtain ⟨L,hL⟩ := isCompact_Icc.bddAbove_image (hc.continuousOn (s := Icc 0 b))
  refine ⟨K+d*|L|,fun t ht => ?_⟩
  have := h.prob t ht.1
  rcases lt_or_eq_of_le ht.1 with hu|hu
  · rw [tagSmoothed,ite_eq_left hu,tag_mix_trace (h.second t ht.1) (hp t hu)]
    exact add_le_add (hK t ht) (mul_le_mul_of_nonneg_left
      ((hL (mem_image_of_mem c ht)).trans (le_abs_self L)) (by positivity))
  · subst t
    rw [tagSmoothed,ite_eq_right (lt_irrefl _)]
    exact (hK 0 ht).trans (le_add_of_nonneg_right (by positivity))

#print axioms tag_width_pos
#print axioms tag_smoothed_cont
#print axioms tag_smoothed_bounded

end
end Landau.Sharp
