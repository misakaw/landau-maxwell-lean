module
public import Sharp.Energy28Pool
public import Sharp.BlurTrace28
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

open Landau.Velocity.Walk

def meanSq (μ : Measure (Space d)) (t : ℝ) (i : Fin d) := Real.exp (-2*t)^2 * Velocity.diagonal μ i

variable {ι : Type*} [Fintype ι] {A : Cloud ι d}

def center (A : Cloud ι d) (t : ℝ) (k : ι) (i : Fin d) := Real.exp (-2*t)*A.z k i

theorem center_pool (A : Cloud ι d) (t : ℝ) :
    pool A.p (fun k i => (center A t k i)^2) = meanSq A.start t := by
  funext i
  unfold meanSq center pool
  rw [A.diagonal_start,Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

variable [NeZero d] {u : ι → Scalar d}

theorem center_mean (hd : 2 ≤ d) (hs : Standard A.start) (ht : 0 ≤ t) (k : ι) (i : Fin d) :
    firstMoment (tagFlow A k t) i = center A t k i :=
  (Blur.first hs (CommonLinear.prescribed_law hd hs (dirac_second (A.z k)) zero_lt_one)
    (System.curve_zero _ _) ht i).value

theorem tag_pool (hv : MomentFlow ν) (he : ν 0 = A.start) (ht : 0 < t) :
    pool A.p (fun k => Velocity.diagonal (tagFlow A k t)) = clockTemp A.start t := by
  obtain ⟨E,_,_,_⟩ := universal_realization hv.dim
  have hs : Standard A.start := he ▸ hv.normal 0 le_rfl
  funext i
  have hm (k : ι) := ((CommonLinear.prescribed_law hv.dim hs (dirac_second (A.z k))
    zero_lt_one).second t ht.le).mean_second i
  have hh := tag_integral (v:=fun k => Velocity.diagonal (tagFlow A k t) i)
    (f:=fun p => (clockPosition E A.start t p i)^2)
    fun k => (hm k).preserving (clock_conditional E hv.dim hs ht k)
  rw [clockTemp_eq hv he ht.le]
  exact hh.value.symm.trans (((hv.normal t ht.le).mean_second i).preserving
    (clock_law E hv he ht)).value

theorem gain_lower (hv : MomentFlow ν) (he : ν 0 = A.start) (ht : 0 < t) (hu : TagLogs A t u) :
    dissipationAt ν t ≤ ∑ k, A.p k * gain (prescribed A.start t) (u k) := by
  obtain ⟨E,_,_,_⟩ := universal_realization hv.dim
  have hs : Standard A.start := he ▸ hv.normal 0 le_rfl
  have hf := hu.family E hv.dim hs ht
  have hh := score_bound hv.dim hv ht (clock_law E hv he ht) hf.scores
  rw [he,hf.cost] at hh
  have hcost (k : ι) : scoreCost (A.atAtom E k) (prescribed A.start t) 1
      (tagScore (clockPosition E A.start t) (u k)) =
      scoreCost (law (u k)) (prescribed A.start t) 1 (tagScore id (u k)) := by
    unfold scoreCost
    refine Finset.sum_congr rfl fun c _ => congrArg
      ((weights (prescribed A.start t) (order d) c / scaling 1 c ^ 2) * ·) ?_
    have hm : Mean (law (u k)) (∫ x, (tagScore id (u k) c x)^2 ∂law (u k))
        (fun x => (tagScore id (u k) c x)^2) :=
      ⟨((hu k).1.mem (MeasurePreserving.id _) c).integrable_sq,rfl⟩
    exact (hm.preserving (hf k).2).value
  simp_rw [hcost] at hh
  simp only [gain,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,A.total,one_mul]
  exact le_sub_iff_add_le.mpr hh

#print axioms center_mean
#print axioms tag_pool
#print axioms gain_lower

end Dual

end
end Landau.Sharp
