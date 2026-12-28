module
public import Sharp.Energy28Contract
public import Sharp.GradDense28Detect
public import Sharp.TagLimits
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Dual

open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

variable {n m l : ℕ} {f g : Space d → ℝ} {i j : Fin d}

open scoped RealInnerProductSpace

variable [IsProbabilityMeasure μ] {U : Bundle μ}

theorem pair_zero_limit {F : ℕ → Scalar d} (h : TagApprox F f)
    (hf : ∀ c, MemLp (X c f) 2 μ) (hz : ∀ n, pair U (F n) = 0) :
    pair U f = 0 := by
  have ha : Tendsto (fun n => pair U (F n)) atTop (𝓝 (pair U f)) :=
    tendsto_finsetSum Finset.univ fun c _ =>
      h.pair (Y:=id) measurable_id c (hf c) (Lp.memLp (U c))
  exact tendsto_nhds_unique ha (tendsto_const_nhds.congr fun n => (hz n).symm)

theorem smooth_pair_zero (hf : ContDiff ℝ ∞ f)
    (hm : ∀ c, MemLp (X c f) 2 μ)
    (hp : ∀ f : Scalar d, ContDiff ℝ ∞ f → HasCompactSupport f → pair U f = 0) :
    pair U f = 0 := by
  have hh := tag_range_approx hf
  refine pair_zero_limit hh hm fun n => ?_
  have ha := tag_clip_approx (hh.smooth n) (K := (n:ℝ)+1)
    (fun x => tagRange_bound n (f x))
  refine pair_zero_limit ha ?_ (fun k => hp _ (ha.smooth k) (clip_compact k _))
  intro c
  refine (hm c).abs.mono' (smooth_X c (hh.smooth n)).continuous.aestronglyMeasurable ?_
  refine ae_of_all _ fun p => ?_
  rw [Real.norm_eq_abs,tagRange_X hf,abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)

/-- Simultaneous approximation for every Cartesian and rotational derivative.
No size assumption on the values of the potential is needed. -/
theorem Tails.closure (h : Tails μ) (hd : Detect μ) (hf : ContDiff ℝ ∞ f)
    (hm : ∀ c, MemLp (X c f) 2 μ) : strip hm ∈ (span μ).topologicalClosure := by
  rw [← (span μ).orthogonal_orthogonal_eq_closure]
  apply (Submodule.mem_orthogonal' _ _).mpr
  intro U hu
  rw [inner_strip]
  apply smooth_pair_zero hf hm
  have hp (n : ℕ) (g : Scalar d) (hg : Poly n g) :
      (∫ x, ∑ i, contract U x i * D i g x ∂μ) = 0 := by
    rw [contract_pair U (fun c => h.lp (hg.channel c)),← inner_strip U
      (fun c => h.lp (hg.channel c))]
    exact ((span μ).mem_orthogonal U).mp hu _ (h.grad_mem hg)
  intro g hg hk
  have hh (c : Channel d) : MemLp (X c g) 2 μ :=
    (smooth_X c hg).continuous.memLp_of_hasCompactSupport (compact_X c hk)
  rw [← contract_pair U hh]
  exact hd (contract U) (h.contract_meas U) (h.contract_exp U) hp _ hg hk

#print axioms Tails.closure

end Dual

end
end Landau.Sharp
