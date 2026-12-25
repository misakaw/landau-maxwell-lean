module
public import Sharp.DualTests
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {d : ℕ} {μ : Measure (Space d)} [IsProbabilityMeasure μ]
  {c : Channel d} {U : Channel d → Space d → ℝ} {f g : Space d → ℝ}

omit [IsProbabilityMeasure μ] in
theorem lp_mean (V W : Lp ℝ 2 μ) :
    Mean μ ⟪V,W⟫ (fun x => V x * W x) := by
  have h := mean_inner (Lp.memLp V) (Lp.memLp W)
  have he (v : Lp ℝ 2 μ) : (Lp.memLp v).toLp _ = v :=
    Lp.ext (Lp.memLp v).coeFn_toLp
  rwa [he V,he W] at h

omit [IsProbabilityMeasure μ] in
theorem test_projection (P : Submodule ℝ (Lp ℝ 2 μ)) (v : Lp ℝ 2 μ) :
    ∃ w : Lp ℝ 2 μ, (∀ z ∈ P, ⟪z,w⟫ = ⟪z,v⟫) ∧
      ∃ f : ℕ → Lp ℝ 2 μ, (∀ n, f n ∈ P) ∧ Tendsto f atTop (𝓝 w) := by
  let K := P.topologicalClosure
  have : CompleteSpace K := P.isClosed_topologicalClosure.completeSpace_coe
  let w := K.starProjection v
  have hw : w ∈ K := (K.orthogonalProjectionOnto v).property
  refine ⟨w,?_,mem_closure_iff_seq_limit.mp hw⟩
  intro z hz
  have h := (K.mem_orthogonal _).mp
    (Submodule.sub_starProjection_mem_orthogonal (K := K) v)
    z (P.le_topologicalClosure hz)
  rw [inner_sub_right] at h
  exact (sub_eq_zero.mp h).symm

theorem weak_projection (hu : WeakScores μ id U)
    (S : Channel d → Lp ℝ 2 μ)
    (hS : ∀ c, ∀ z ∈ testSpace μ c, ⟪z,S c⟫ = ⟪z,((hu c).1.toLp _)⟫) :
    WeakScores μ id (fun c => S c) := by
  intro a
  refine ⟨Lp.memLp _,fun n x => ?_⟩
  obtain ⟨k,g,hk,he,hg⟩ := kernel_tests a n x
  let Z := (test_mem μ k).toLp k
  have hz : Z ∈ testSpace μ a := ⟨k,g,hk,(test_mem μ k).coeFn_toLp⟩
  have h₁ := (mean_inner (test_mem μ k) (Lp.memLp (S a))).value
  rw [show (Lp.memLp (S a)).toLp _ = S a from Lp.ext (Lp.memLp _).coeFn_toLp,
    hS a Z hz,← (mean_inner (test_mem μ k) (hu a).1).value,hk μ U hu] at h₁
  rw [he,hg] at h₁
  exact h₁

#print axioms lp_mean
#print axioms test_projection
#print axioms weak_projection
end
end Landau.Sharp
