module
public import Sharp.CenterMoments28
public import Sharp.PeakFisher28
public import Landau.Nonnegative
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Center

open Landau.Dynamics Landau.Velocity.Atom

open Chord

variable [NeZero d]

theorem moment (hd : 2 ≤ d) (hb : b ∈ Icc (0:ℝ) 1) (ht : 0 < t)
    {u : Space d → ℝ} (hu : Peak.Slice (point d b) t u) (i : Fin d) :
    Velocity.temp u i = meanWidth (Peak.reference (point d b)) t i := by
  have h := valid (d := d) hb
  change diagonal (law u) i = _
  rw [← hu.2]
  apply second (Peak.ref_standard h) (Peak.linear hd h) _ i ht.le
  rw [central,Peak.branch_zero,zero]

theorem width_pos (hd : 2 ≤ d) (hb : b ∈ Icc (0:ℝ) 1) (ht : 0 < t) (i : Fin d) :
    0 < meanWidth (Peak.reference (point d b)) t i := by
  obtain ⟨u,hu,_⟩ := Peak.slice_exists hd (valid (d := d) hb) ht
  have hp : IsProbabilityMeasure (law u) := hu.2 ▸ (Peak.linear hd (valid hb)).prob t ht.le
  rw [← moment hd hb ht hu]
  exact hu.1.temp_pos i

def axisCost (μ : Measure (Space d)) (t : ℝ) (i : Fin d) :=
  prescribed μ t i / meanWidth μ t i

theorem fisher_lower (hd : 2 ≤ d) (hb : b ∈ Icc (0:ℝ) 1) (ht : 0 < t) :
    (Real.exp (2*t)-1)*((∑ i, axisCost (Peak.reference (point d b)) t i)-d) ≤
      Peak.value (point d b) t := by
  have h := valid (d := d) hb
  obtain ⟨u,hu,_⟩ := Peak.slice_exists hd h ht
  have hp : IsProbabilityMeasure (law u) := hu.2 ▸ (Peak.linear hd h).prob t ht.le
  rw [Peak.value_eq hd h ht hu,fisher]
  have he : 0 < Real.exp (2*t)-1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
  apply mul_le_mul_of_nonneg_left _ he.le
  gcongr 1
  have hr : 0 ≤ Rotation.vMean u / order d := div_nonneg rotation_nonneg (order_pos hd).le
  apply le_trans _ (le_add_of_nonneg_left hr)
  refine Finset.sum_le_sum fun i _ => ?_
  rw [axisCost,← moment hd hb ht hu,div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (hu.1.info_lower i)
    (((Peak.ref_standard h).prescribed_allowed hd ht.le).nonneg i)

#print axioms fisher_lower

end Center

end
end Landau.Sharp
