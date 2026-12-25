module
public import Sharp.Payoff
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {d : ℕ} {μ : Measure (Space d)} [IsProbabilityMeasure μ]
  {c : Channel d} {U : Channel d → Space d → ℝ} {f g : Space d → ℝ}

/-- The bounded continuous tests detect the exact energy. The projection
is made separately in each channel. -/
theorem cost_of_dual (hu : WeakScores μ id U)
    {M : Space d} {B : ℝ} (h : DualBound μ M B) :
    ∃ S : Channel d → Space d → ℝ, WeakScores μ id S ∧ scoreCost μ M 1 S ≤ B := by
  choose V hV hh using fun a => test_projection (testSpace μ a) ((hu a).1.toLp _)
  choose v hv hlim using hh
  refine ⟨fun a => V a,weak_projection hu V hV,?_⟩
  have hseq (n : ℕ) : (∑ a, weights M (order d) a *
      (2*⟪v a n,V a⟫ - ⟪v a n,v a n⟫)) ≤ B := by
    choose F G hg hf using fun a => show ∃ f g : BTest d, Tests a f g ∧
        v a n =ᵐ[μ] (f : Space d → ℝ) from hv a n
    have hx := h F G hg
    rw [(mean_payoff hu M F G hg (fun a => v a n) hf).value] at hx
    simp_rw [fun a => hV a (v a n) (hv a n)]
    exact hx
  refine le_of_tendsto_of_tendsto' (g := fun _ : ℕ => B) (f := fun n =>
    ∑ a, weights M (order d) a * (2*⟪v a n,V a⟫ - ⟪v a n,v a n⟫))
    (b := atTop) ?_ tendsto_const_nhds hseq
  unfold scoreCost
  refine tendsto_finsetSum Finset.univ fun a _ => ?_
  have he : scaling (1:ℝ) a = 1 := by cases a <;> rfl
  have he' : (∫ x, V a x ^ 2 ∂μ) = ⟪V a,V a⟫ := by
    simp_rw [pow_two]
    exact (lp_mean (V a) (V a)).value
  rw [he,one_pow,div_one,he',show ⟪V a,V a⟫ = 2*⟪V a,V a⟫ - ⟪V a,V a⟫ by ring]
  exact tendsto_const_nhds.mul ((tendsto_const_nhds.mul
    ((hlim a).inner tendsto_const_nhds)).sub ((hlim a).inner (hlim a)))

variable {ν : Curve d} {t : ℝ}

theorem dual_iff (hv : MomentFlow ν) (ht : 0 < t) (B : ℝ) :
    dissipationAt ν t + (d:ℝ) ≤ B ↔ DualBound (ν t) (prescribed (ν 0) t) B := by
  have hn := hv.normal t ht.le
  have := hn.prob
  have hY := MeasurePreserving.id (ν t)
  obtain ⟨S,hs,he⟩ := (score_minimum hv.dim hv ht hY).1
  constructor
  · intro hb F G hg
    have hw (a) : 0 ≤ weights (prescribed (ν 0) t) (order d) a := by
      rw [← hv.prescribed_eq ht.le]
      rcases a with i|⟨i,j⟩
      · exact hn.diffusivity_nonneg hv.dim i
      exact div_nonneg zero_le_one (mul_nonneg (by norm_num) (order_pos hv.dim).le)
    exact (dual_le_cost hs _ hw F G hg).trans (he.trans_le hb)
  intro h
  obtain ⟨W,hw,hc⟩ := cost_of_dual hs h
  exact (score_bound hv.dim hv ht hY hw).trans hc

#print axioms cost_of_dual
#print axioms dual_iff
end
end Landau.Sharp
