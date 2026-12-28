module
public import Sharp.PeakLinear28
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


variable {x : Point m d}

/-- A fixed positive proportion of the auxiliary normalized datum is
the entire visible part. This is uniform over all masses and locations. -/
theorem domination (x : Point m d) :
    origin x ≤ ENNReal.ofReal 4 • augmented x := by
  let m' := fun j : Unit ⊕ (Fin m × Bool) =>
    ENNReal.ofReal (augWeight x (Sum.inr j)) • Measure.dirac (augLabel x (Sum.inr j))
  have he : augmented x = ENNReal.ofReal (1/4) • origin x + ∑ j, m' j := by
    rw [augmented,atomic,Fintype.sum_sum_type,origin,atomic,Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    change ENNReal.ofReal (x.1 k/4) • Measure.dirac (label x k) = _
    rw [smul_smul,← ENNReal.ofReal_mul (by norm_num)]
    ring_nf
  rw [he,smul_add,smul_smul,← ENNReal.ofReal_mul (by norm_num),
    show (4:ℝ)*(1/4) = 1 by norm_num,ENNReal.ofReal_one,one_smul]
  exact le_add_of_nonneg_right bot_le

theorem aug_prescribed (hx : Valid x) :
    prescribed (augmented x) = prescribed (reference x) := by
  ext t i
  simp only [prescribed,diffusivity,aug_temp hx,ref_temp hx]

variable [NeZero d]

theorem aug_clock (hd : 2 ≤ d) (E : Experiment d) (hx : Valid x) (ht : 0 < t) :
    MeasurePreserving (clockPosition E (augmented x) t) (E.P.prod (origin x)) (lawAt x t) := by
  let _ := origin_prob hx
  refine ⟨clock_meas _ _ _,?_⟩
  have he : Walk.physical (augmented x) = Walk.physical (reference x) := by
    unfold Walk.physical
    simp only [aug_prescribed hx]
  rw [separate_clock E _ _ (origin_second x) ht,he]
  exact (lawAt_physical hd hx ht).symm

theorem org_le (E : Experiment d) (hx : Valid x) :
    E.P.prod (origin x) ≤ ENNReal.ofReal 4 • E.P.prod (augmented x) := by
  let _ := origin_prob hx
  let _ := (aug_standard hx).prob
  rw [← Measure.prod_smul_right]
  exact Measure.prod_mono le_rfl (domination _)

#print axioms aug_clock
#print axioms org_le

end Peak

end
end Landau.Sharp
