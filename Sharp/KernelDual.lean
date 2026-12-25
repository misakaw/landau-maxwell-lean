module
public import Sharp.KernelSpan
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {d : ℕ} {μ : Measure (Space d)} [IsProbabilityMeasure μ]
  {c : Channel d} {U : Channel d → Space d → ℝ} {f g : Space d → ℝ}

theorem kernel_projection (hu : WeakScores μ id U)
    (S : Channel d → Lp ℝ 2 μ)
    (hS : ∀ c, ∀ z ∈ kernelSpace μ c, ⟪z,S c⟫ = ⟪z,((hu c).1.toLp _)⟫) :
    WeakScores μ id (fun c => S c) := by
  intro a
  refine ⟨Lp.memLp _,fun n x => ?_⟩
  obtain ⟨k,g,hk,he,hg⟩ := kernel_tests a n x
  let Z := (test_mem μ k).toLp k
  have hz : Z ∈ kernelSpace μ a := ⟨k,g,.basic n x k g he hg,(test_mem μ k).coeFn_toLp⟩
  have h₁ := (mean_inner (test_mem μ k) (Lp.memLp (S a))).value
  rw [show (Lp.memLp (S a)).toLp _ = S a from Lp.ext (Lp.memLp _).coeFn_toLp,
    hS a Z hz,← (mean_inner (test_mem μ k) (hu a).1).value,hk μ U hu] at h₁
  rw [he,hg] at h₁
  exact h₁


def KernelBound (P : Measure (Space d)) (M : Space d) (B : ℝ) : Prop :=
  ∀ F G : Channel d → BTest d, (∀ c, KernelPair c (F c) (G c)) →
    (∫ x, payoff M F G x ∂P) ≤ B

theorem cost_of_kernels (hu : WeakScores μ id U)
    {M : Space d} {B : ℝ} (h : KernelBound μ M B) :
    ∃ S : Channel d → Space d → ℝ, WeakScores μ id S ∧ scoreCost μ M 1 S ≤ B := by
  choose V hV hh using fun a => test_projection (kernelSpace μ a) ((hu a).1.toLp _)
  choose v hv hlim using hh
  refine ⟨fun a => V a,kernel_projection hu V hV,?_⟩
  have hseq (n : ℕ) : (∑ a, weights M (order d) a *
      (2*⟪v a n,V a⟫ - ⟪v a n,v a n⟫)) ≤ B := by
    choose F G hg hf using fun a => show ∃ f g : BTest d, KernelPair a f g ∧
        v a n =ᵐ[μ] (f : Space d → ℝ) from hv a n
    have hx := h F G hg
    rw [(mean_payoff hu M F G (fun a => (hg a).tests) (fun a => v a n) hf).value] at hx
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

theorem kernel_iff (hv : MomentFlow ν) (ht : 0 < t) (B : ℝ) :
    dissipationAt ν t + (d:ℝ) ≤ B ↔ KernelBound (ν t) (prescribed (ν 0) t) B := by
  constructor
  · exact fun h F G hf => (dual_iff hv ht B).mp h F G fun a => (hf a).tests
  intro h
  have := (hv.normal t ht.le).prob
  have hY := MeasurePreserving.id (ν t)
  obtain ⟨S,hs,_⟩ := (score_minimum hv.dim hv ht hY).1
  obtain ⟨W,hw,hc⟩ := cost_of_kernels hs h
  exact (score_bound hv.dim hv ht hY hw).trans hc

#print axioms kernel_iff

end
end Landau.Sharp
