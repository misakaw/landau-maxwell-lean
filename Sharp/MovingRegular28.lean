module
public import Sharp.MovingGood28
public import Sharp.MovingProfile28
public import Sharp.MovingFisher28
public import Sharp.MovingProject28
public import Sharp.LabelTail28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Moving

open Landau.Velocity.Atom

variable {j i k : Fin d} {v w : Space d}


variable [NeZero d] {ι : Type*} [Fintype ι] {A : Cloud ι d}

def component (A : Cloud ι d) (j : Fin d) (k : ι) (t : ℝ) :=
  output j t A.start (label j t (A.z k))

instance prob_component (A : Cloud ι d) (j : Fin d) (k : ι) (t : ℝ) :
    IsProbabilityMeasure (component A j k t) := Moving.prob_output _ _ _ _

/-- The rescaled entropy of an actual positive-time branch, with the
same normalization for all labels and no dependence on their masses. -/
theorem component_control (hd : 2 ≤ d) (hs : Standard A.start) (ht : 0 < t)
    (hR : 1/2 ≤ thermalFactor d t)
    (hδ : MinDiffusion A.start (diffusivity A.start j)) (k : ι) :
    Good (component A j k t) ∧ H (component A j k t) =
      entropyAt (tagFlow A k) t + ((d:ℝ)+1)/2 * Real.log t := by
  obtain ⟨u,hu,he,hi⟩ := tag_score hd hs ht hR hδ k
  have hp : IsProbabilityMeasure (law u) := by
    rw [← he]
    exact (Cloud.tagged_branches hs hd zero_lt_one k).1.prob t ht.le
  have hmap : (component A j k t).map (fromAtom (frame j) (A.z k) t) = law u :=
    (tag_eq hd hs j ht k).trans he
  constructor
  · refine ⟨_,identify_profile ht (density hu) hmap,?_⟩
    simpa only [show (1:ℝ)+2 = 3 by norm_num] using
      prepared_profile_bv hu (A.z k) t ht 2 hi
  · change H (component A j k t) = H (tagFlow A k t) + _
    rw [he]
    exact rescaled_entropy hd ht hu hmap

variable {I : ℕ → Type*} [∀ n, Fintype (I n)]
    {B : ∀ n, Cloud (I n) d} {k : ∀ n, I n} {τ : ℕ → ℝ} {c : ℝ}

theorem component_limit (hd : 2 ≤ d) (hs : ∀ n, Standard (B n).start)
    (hδ : ∀ n, MinDiffusion (B n).start (diffusivity (B n).start j))
    (ht : Tendsto τ atTop (𝓝[>] 0))
    (hc : Tendsto (fun n => diffusivity (B n).start j / τ n) atTop (𝓝 c))
    (hv : Tendsto (fun n => label j (τ n) ((B n).z (k n))) atTop (𝓝 v)) :
    Tendsto (fun n => entropyAt (tagFlow (B n) (k n)) (τ n) +
      ((d:ℝ)+1)/2 * Real.log (τ n)) atTop (𝓝 (H (tangent j c v))) := by
  have hh : ∀ᶠ n in atTop, Good (component (B n) j (k n) (τ n)) ∧
      H (component (B n) j (k n) (τ n)) = entropyAt (tagFlow (B n) (k n)) (τ n) +
        ((d:ℝ)+1)/2 * Real.log (τ n) := by
    filter_upwards [ht.eventually self_mem_nhdsWithin,(Small.factor_one d ht).eventually
      (lt_mem_nhds (show (1:ℝ)/2 < 1 by norm_num))] with n hn hr
    exact component_control hd (hs n) hn (le_of_lt hr) (hδ n) (k n)
  have hl := continuous_H hd (Eventually.of_forall hs) ht hc hv (hh.mono fun _ h => h.1)
  exact hl.2.2.2.congr' (hh.mono fun _ h => h.2)

#print axioms component_limit

end Moving

end
end Landau.Sharp
