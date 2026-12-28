module
public import Sharp.Energy28Value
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

def gain (M : Space d) (u : Scalar d) :=
  scoreCost (law u) M 1 (tagScore id u) - (d:ℝ)

variable {u : Scalar d}

theorem field_sub (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hm : ∀ c, MemLp (X c f) 2 μ) (hn : ∀ c, MemLp (X c g) 2 μ) (c : Channel d) :
    MemLp (X c (fun x => f x - g x)) 2 μ := by
  rw [show X c (fun x => f x - g x) = fun x => X c f x - X c g x from
    funext fun x => X_subtract x c hf hg]
  exact (hm c).sub (hn c)

theorem byParts_sub (hu : TagFields u) (M : Space d) (hf : ContDiff ℝ ∞ f)
    (hm : ∀ c, MemLp (X c f) 2 (law u)) :
    byParts M u (fun x => f x - u x) = byParts M u f - byParts M u u := by
  have he (c : Channel d) {v : Scalar d} (hv : MemLp v 2 (law u)) :
      (∫ x, X c (fun y => f y-u y) (id x) * v x ∂law u) =
      (∫ x, X c f (id x) * v x ∂law u) - ∫ x, X c u (id x) * v x ∂law u := by
    simp_rw [X_subtract _ c hf hu.smooth,sub_mul]
    exact integral_sub ((hm c).integrable_mul hv) ((hu.field c).integrable_mul hv)
  have ha : tagPairing (law u) id M (tagScore id u) (fun x => f x - u x) =
      tagPairing (law u) id M (tagScore id u) f -
      tagPairing (law u) id M (tagScore id u) u := by
    unfold tagPairing
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [he c (hu.mem (MeasurePreserving.id _) c),mul_sub]
  have hb : workPair (law u) (fun x => f x - u x) id id =
      workPair (law u) f id id - workPair (law u) u id id := by
    unfold workPair
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => he (.inl i) (hu.second.velocity i)
  unfold byParts
  rw [ha,hb]
  ring

theorem byParts_minus [IsProbabilityMeasure (law u)] (hu : TagFields u) (M : Space d)
    (hf : ContDiff ℝ ∞ f) (hm : ∀ c, MemLp (X c f) 2 (law u)) :
    byParts M u (fun x => f x - u x) = byParts M u f + gain M u := by
  rw [byParts_sub hu M hf hm]
  unfold byParts
  rw [tag_self,tag_work _ _ _ u,hu.unit (MeasurePreserving.id _)]
  unfold gain
  ring

#print axioms byParts_minus

end Dual

end
end Landau.Sharp
