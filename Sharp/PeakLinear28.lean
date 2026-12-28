module
public import Sharp.PeakTagged28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Peak

open Landau.Velocity.Atom Landau.Dynamics

variable {m : ℕ} {A : Cloud (Fin m) d}


variable [NeZero d] {x : Point m d}

theorem branch_linear (hd : 2 ≤ d) (hx : Valid x) (k : Fin m) :
    LinearLaw (prescribed (reference x)) (fun t => branch x t k) := by
  obtain ⟨s,C,f,hC,he,hf⟩ := common_cloud hd hx
  have h : LinearLaw (prescribed (reference x)) (tagFlow C (f k)) := by
    rw [← he]
    exact (Cloud.tagged_branches hC hd zero_lt_one (f k)).1
  refine ⟨hd,fun _ _ => inferInstance,?_,?_,?_,?_⟩
  · intro t ht
    rw [hf t ht k]
    exact h.second _ ht
  · intro b hb
    obtain ⟨K,hK⟩ := h.bounded b hb
    exact ⟨K,fun t ht => by rw [hf t ht.1 k]; exact hK t ht⟩
  · intro φ hφ hc
    exact (h.cont φ hφ hc).congr fun t ht => by rw [hf t ht k]
  · intro φ hφ hc
    refine (h.equation φ hφ hc).congr_on ?_ ?_
    · exact fun t ht => by rw [hf t ht k]
    · exact fun t ht => by rw [hf t ht k]

/-- The compactified law solves the linear Landau equation with the
full temperature path, even at a point with lost second moments. -/
theorem linear (hd : 2 ≤ d) (hx : Valid x) :
    LinearLaw (prescribed (reference x)) (lawAt x) := by
  have hm := branch_linear hd hx
  refine ⟨hd,fun _ _ => lawAt_prob hx _,?_,?_,?_,?_⟩
  · intro t ht
    apply moments_of_weight
    rw [lawAt,integrable_finsetSum_measure]
    exact fun i _ => (integrable_weight ((hm i).second t ht)).smul_measure ENNReal.ofReal_ne_top
  · intro b hb
    choose C hC using fun k => (hm k).bounded b hb
    refine ⟨∑ k, x.1 k * C k,fun t ht => ?_⟩
    rw [integral_lawAt hx t (fun k => ((hm k).second t ht.1).total.integrable)]
    exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hC k t ht) (hx.nonneg k)
  · intro φ hφ hc
    refine (continuousOn_finsetSum Finset.univ fun k _ =>
      (continuousOn_const (c := x.1 k)).mul ((hm k).cont φ hφ hc)).congr ?_
    exact fun t _ => pairing_law hx t hφ hc
  · intro φ hφ hc
    refine (time_sum x.1 (fun k => (hm k).equation φ hφ hc)).congr_on ?_ ?_
    · exact fun t _ => (pairing_law hx t hφ.continuous hc).symm
    · exact fun t _ => (pairing_law hx t (smooth_backward _ hφ).continuous
        (compact_backward _ hc)).symm

#print axioms linear

end Peak

end
end Landau.Sharp
