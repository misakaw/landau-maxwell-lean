module
public import Sharp.BlurFields28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Blur

open Landau.Dynamics Landau.Velocity.Atom

variable {x y z : Space d} {α β q δ : ℝ}

variable [NeZero d] {E : Experiment d} {ρ : Measure (Space d)}
    {V : World d → Space d} {ι : Type*} [Fintype ι] {A : Cloud ι d}
    {u : ι → Space d → ℝ} {i j : Fin d}

variable {Y Z : Sample d → Space d}


def pair (E : Experiment d) (A : Cloud ι d) (b : ℝ) (Y : Sample d → Space d)
    (u : ι → Space d → ℝ) (Z : Sample d → Space d) :=
  ∑ i, ∫ p, U A Y u i p * Z p i ∂space E A.start b

theorem Fields.pair (h : Fields E A b Y u)
    (hm : ∀ k i, MemLp (fun p => Z p i) 2 (sectionLaw E A k b)) :
    Blur.pair E A b Y u Z = ∑ k, A.p k * tangentPair (sectionLaw E A k b)
      (tagScore Y (u k)) Z := by
  have ha (i : Fin d) : Mean (space E A.start b)
      (∑ k, A.p k * ∫ p, tagScore Y (u k) (.inl i) p * Z p i ∂sectionLaw E A k b)
      (fun p => U A Y u i p * Z p i) := by
    refine average_sample h.1 fun k => ?_
    have hi : Integrable (fun p => tagScore Y (u k) (.inl i) p * Z p i)
        (sectionLaw E A k b) :=
      ((h.2 k).1.mem (h.2 k).2 _).integrable_mul (hm k i)
    have he : (fun p => U A Y u i p * Z p i) =ᵐ[sectionLaw E A k b]
        (fun p => tagScore Y (u k) (.inl i) p * Z p i) := by
      filter_upwards [score_ae E A k h.1 Y u i] with p hp
      rw [hp]
    exact ⟨hi.congr he.symm,integral_congr_ae he⟩
  simp only [Blur.pair,tangentPair,fun i => (ha i).value,Finset.mul_sum]
  exact Finset.sum_comm

variable (H : Interpolation ρ A.start a δ)
include H

variable (hv : VelocityLimit E ρ A.start a t V)
include hv

theorem Interpolation.section_cost (hδ : 0 < δ) (ht : 0 < t)
    (hu : TagLogs A t u) (k : ι) :
    scoreCost (A.atAtom E k) (prescribed A.start t) 1
        (tagScore (clockPosition E A.start t) (u k)) =
      (d:ℝ) + tangentPair (sectionLaw E A k (δ*scale t))
        (tagScore (output E ρ a t) (u k)) (lift V (heatSpeed t)) := by
  have := section_prob E A k (mul_pos hδ (scale_range ht).1)
  have hl : LinearLaw (prescribed A.start) (tagFlow A k) :=
    CommonLinear.prescribed_law H.dim H.input (dirac_second (A.z k)) zero_lt_one
  have hh := Work.linear_work hl (prescribed_cont A.start) ht (H.tangent hv hδ ht k)
    (hu k).1 (hu k).2
  rw [tag_work,production] at hh
  rw [Work.observed_fisher (hu k).1 ((hu.family E H.dim H.input ht) k).2]
  linarith only [hh]

/-- Dominate the actual dissipation by the work on a product space,
retaining the independent Gaussian in the velocity. -/
theorem Interpolation.work (hδ : 0 < δ) (ht : 0 < t)
    (hn : MomentFlow ν) (he : ν 0 = A.start) (hu : TagLogs A t u) :
    dissipationAt ν t ≤ pair E A (δ * scale t) (output E ρ a t) u (lift V (heatSpeed t)) := by
  have hm := hu.family E H.dim H.input ht
  have hh := score_bound H.dim hn ht (clock_law E hn he ht) hm.scores
  rw [he,hm.cost] at hh
  rw [(H.family E hδ ht hu).pair (fun k => (H.tangent hv hδ ht k).2.1)]
  simp_rw [H.section_cost hv hδ ht hu,mul_add,Finset.sum_add_distrib,
    ← Finset.sum_mul,A.total,one_mul] at hh
  linarith only [hh]

#print axioms Interpolation.work

end Blur

end
end Landau.Sharp
