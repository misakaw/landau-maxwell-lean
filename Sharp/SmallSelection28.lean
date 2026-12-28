module
public import Sharp.SmallCompact28
public import Sharp.FixedBounds
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Small

open Landau.Dynamics

variable {B : ℝ} {K : Set ℝ}

theorem min_exists (hv : MomentFlow ν) :
    ∃ i, MinDiffusion (ν 0) (diffusivity (ν 0) i) := by
  have hd := hv.dim
  have : NeZero d := ⟨by omega⟩
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ (diffusivity (ν 0))
    Finset.univ_nonempty
  exact ⟨i,min_of_lower hv ((hv.normal 0 le_rfl).diffusivity_nonneg hd i)
    (fun j => hi j (Finset.mem_univ _))⟩

theorem fixed_moment_bound (hd : 2 ≤ d) (ht : 0 < t)
    (hcap : ∀ ξ : Curve d, MomentFlow ξ → ScaledD ξ t ≤ B) :
    scaledSupremum d t ≤ B := by
  apply (fixed_bound_iff hd ht).mpr
  intro ξ hw hn
  obtain ⟨P,_,hp,hP⟩ := hn.axes
  have hm := P.standard_path zero_lt_one hw hP
  rw [ScaledD,← (hw.frame_at (static_estimate hd) hn hp ht).2]
  exact hcap _ hm

theorem offer_alternative (hv : MomentFlow ν) (ht : 0 < t)
    (hbad : (d:ℝ)+1 < ScaledD ν t) :
    ∃ i : Fin d, MinDiffusion (ν 0) (diffusivity (ν 0) i) ∧
      diffusivity (ν 0) i/t ∈ Icc 0 (relaxationRate d/2) := by
  obtain ⟨i,hi⟩ := min_exists hv
  refine ⟨i,hi,ramp_ratio hv.dim ht ?_ hi⟩
  by_contra! hh
  exact hbad.not_ge (ramp_early hv ht (fun j => hh.trans (hi.2.2 j)))

theorem compact_reduction (hd : 2 ≤ d) (hK : IsCompact K)
    (hb : ∀ c ∈ K, 0 ≤ c ∧ order d + 2*hotCost (relaxationRate d) c < B) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ ξ : Curve d, MomentFlow ξ →
      ∀ i : Fin d, diffusivity (ξ 0) i/t ∈ K →
        ScaledD ξ t ≤ scaledOffer (ξ 0) i t → ScaledD ξ t < B := by
  filter_upwards [uniform_offer hd hK hb] with t h
  intro ξ hv i hi hξ
  exact hξ.trans_lt (h i _ (hv.normal 0 le_rfl) hi)

#print axioms min_exists
#print axioms fixed_moment_bound
#print axioms offer_alternative
#print axioms compact_reduction

end Small

end
end Landau.Sharp
