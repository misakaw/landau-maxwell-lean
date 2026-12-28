module
public import Sharp.LinearPoint28
public import Sharp.MovingRegular28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace CommonLinear

open Landau.Dynamics Landau.Velocity.Atom

variable {M : ℝ → Fin d → ℝ} {x : Space d} {f : Space d → ℝ} {C : ℝ}
    {ξ : Curve d}

variable [NeZero d] {j : Fin d} {δ β : ℝ}

theorem kernel (hd : 2 ≤ d) (hμ : Standard μ) (hδ : MinDiffusion μ δ)
    (z : Space d) (ht : 0 < t) :
    ∃ u, Prepared u ∧ tagLaw μ z 1 t = law u := by
  have hl := tagResidualSystem_linear_solution hμ hd hδ.1 hδ.2.2 z
  let _ := hl.prob t ht.le
  have hp := bandClock_pos_of_pos hd hδ.1 hδ.2.1 ht
  exact ⟨_,(hl.second t ht.le).prepared_mix_general 1 hp,heat hd hμ hδ z zero_lt_one ht⟩

theorem score (hd : 2 ≤ d) (hs : Standard μ) (ht : 0 < t)
    (hR : 1/2 ≤ thermalFactor d t)
    (hδ : MinDiffusion μ (diffusivity μ j)) (z : Space d) :
    ∃ u, Prepared u ∧ tagLaw μ z 1 t = law u ∧
      ∀ i, Landau.Velocity.Atom.width (Moving.frame j) t i ^ 2 * info u i ≤ 2 := by
  obtain ⟨β,hβ,hu⟩ := chord_top hd hs hδ
  obtain ⟨u,hp,he⟩ := kernel hd hs hδ z ht
  have hl := prescribed_law hd hs (dirac_second z) zero_lt_one
  have : IsProbabilityMeasure (law u) := by
    rw [← he]
    exact hl.prob t ht.le
  refine ⟨u,hp,he,fun i => ?_⟩
  have hk : info u i ≤ chordInfo μ (diffusivity μ j) ((d:ℝ)/order d) t i := by
    refine compact_score_test_bound hp i _ fun φ hφ hc => ?_
    have hi : tagLaw μ z 1 t = tagLaw μ z t t :=
      mesh_independent hd hs (dirac_second z) zero_lt_one ht ht.le
    rw [← he,hi]
    exact chord_weak hd hs hδ β hβ hu ht z i hφ hc
  exact (mul_le_mul_of_nonneg_left (hk.trans (Small.upper_majorizes hd hs ht hδ rfl i))
    (sq_nonneg _)).trans (Moving.width_upper hd ht hR hδ.1 hδ.2.1 j i)

theorem control (hd : 2 ≤ d) (hs : Standard μ) (ht : 0 < t)
    (hR : 1/2 ≤ thermalFactor d t)
    (hδ : MinDiffusion μ (diffusivity μ j)) (v : Space d) :
    Moving.Good (Moving.output j t μ v) ∧ Moving.H (Moving.output j t μ v) =
      entropyAt (tagLaw μ (Moving.start j t v) 1) t + ((d:ℝ)+1)/2 * Real.log t := by
  let z := Moving.start j t v
  obtain ⟨u,hu,he,hi⟩ := score hd hs ht hR hδ z
  have hp : IsProbabilityMeasure (law u) := by
    rw [← he]
    exact (prescribed_law hd hs (dirac_second z) zero_lt_one).prob t ht.le
  have hmap : (Moving.output j t μ v).map (fromAtom (Moving.frame j) z t) = law u :=
    (projection hd hs j ht v).trans he
  constructor
  · refine ⟨_,Moving.identify_profile ht (Moving.density hu) hmap,?_⟩
    simpa only [show (1:ℝ)+2 = 3 by norm_num] using prepared_profile_bv hu z t ht 2 hi
  · change Moving.H (Moving.output j t μ v) = Moving.H (tagLaw μ z 1 t) + _
    rw [he]
    exact Moving.rescaled_entropy hd ht hu hmap

#print axioms control

end CommonLinear

end
end Landau.Sharp
