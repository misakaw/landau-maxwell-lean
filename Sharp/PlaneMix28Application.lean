module
public import Sharp.PlaneMix28Load
public import Sharp.BlurControl28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace PlaneMix

open Landau.Dynamics Landau.Velocity.Atom PlaneAxis

variable {ρ : Measure (Space 2)} {ξ : Curve 2} {z : ℝ} {j i : Fin 2}


theorem used_chord (hs : Standard ρ) (hj : diffusivity ρ j < 1) :
    MinDiffusion ρ (diffusivity ρ j) ∧
    ∀ i, diffusivity ρ i ≤ 2-diffusivity ρ j := by
  refine ⟨⟨(full_range hs j).1,hj.le,?_⟩,?_⟩
  · intro i
    by_cases hi : i=j
    · subst i;exact le_rfl
    rw [other hs hi]
    linarith
  intro i
  by_cases hi : i=j
  · subst i;linarith
  exact (other hs hi).le

theorem price_bound (ht : 0 < t) (hb : Compared t) (hv : Segment t) (hn : MomentFlow ξ)
    (hj : diffusivity (ξ 0) j < 1) :
    scale t*dissipationAt ξ t ≤ total (diffusivity (ξ 0) j) t := by
  have hs := hn.normal 0 le_rfl
  obtain ⟨h₁,h₂⟩ := used_chord hs hj
  have he := chord_price hn rfl hs ht h₁
    (show diffusivity (ξ 0) j < 2-diffusivity (ξ 0) j by linarith)
    (by linarith [h₁.1]) h₂
  exact mul_le_mul_of_nonneg_left (he.trans (mixed_price ht hb hv hs j)) (scale_range ht).1.le

def BeamComparison : Prop :=
  ∀ t : ℝ, 0 < t → chi t ≤ 1/5 → Compared t

def ConvexComparison : Prop :=
  ∀ t : ℝ, 0 < t → Segment t

def Forward : Prop :=
  ∀ ξ : Curve 2, MomentFlow ξ → ∀ b, cutoff ≤ b →
    ScaledD ξ cutoff ≤ 3 → ScaledD ξ b ≤ 3

theorem short_time (hc : BeamComparison) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ ξ : Curve 2, MomentFlow ξ → ScaledD ξ t ≤ 3 := by
  filter_upwards [Blur.Plane.short_reduction,self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (show (0:ℝ) < 1/10 by norm_num))] with t hh ht hu
  change t < 1/10 at hu
  have he : chi t ≤ 1/5 := by rw [chi];linarith [Real.add_one_le_exp (-t)]
  exact hh ((hc t ht he).short ht hu.le)

theorem tube_before_cutoff (hc : BeamComparison) (hv : ConvexComparison) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∀ ξ : Curve 2, MomentFlow ξ →
      ∀ j, diffusivity (ξ 0) j ≤ ε → ∀ t ∈ Ioc 0 cutoff, ScaledD ξ t ≤ 3 := by
  obtain ⟨a,ha,he⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (short_time hc)
  obtain ⟨ε,hε,hε',hm⟩ := uniform_margin ha
  refine ⟨ε,hε,hε',?_⟩
  intro ξ hn j hj t ht
  rcases le_total t a with h|h
  · exact he ⟨ht.1,h⟩ ξ hn
  have hb := hc t ht.1 ((chi_mono ht.2).trans_eq chi_cutoff)
  have hl := hm _ ⟨(full_range (hn.normal 0 le_rfl) j).1,hj⟩ t ⟨h,ht.2⟩
  exact (scaled_strict ((price_bound ht.1 hb (hv t ht.1) hn
    (lt_of_le_of_lt hj hε')).trans_lt hl)).le

theorem tube (hc : BeamComparison) (hv : ConvexComparison) (hf : Forward) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∀ ξ : Curve 2, MomentFlow ξ →
      ∀ j, diffusivity (ξ 0) j ≤ ε → ∀ t, 0 < t → ScaledD ξ t ≤ 3 := by
  obtain ⟨ε,hε,hε',he⟩ := tube_before_cutoff hc hv
  refine ⟨ε,hε,hε',?_⟩
  intro ξ hn j hj t ht
  rcases le_total t cutoff with h|h
  · exact he ξ hn j hj t ⟨ht,h⟩
  exact hf ξ hn t h (he ξ hn j hj cutoff ⟨cutoff_pos,le_rfl⟩)

#print axioms price_bound
#print axioms short_time
#print axioms tube

end PlaneMix

end
end Landau.Sharp
