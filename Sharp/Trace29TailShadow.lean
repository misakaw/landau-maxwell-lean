module
public import Sharp.Trace29TailObserve
public import Sharp.TangentGap28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Trace29Tail
open Chime (Moments)
open Lyre (Light)
open Tangent
open ShadowLaw
variable {q : ℕ} {k : Fin (q+1)} {v x y : Space (q+1)}

theorem normalized_side_r2 (hq : 0 < q) :
    r2 (Tangent.side k y) = Tangent.width q (v k) * r2 (Tangent.first k v y) := by
  have hw := Tangent.width_pos hq (v k)
  unfold Tangent.first Tangent.normalize
  simp only [r2, div_pow, Real.sq_sqrt hw.le]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  field_simp [hw.ne']

theorem normalized_side_coord (hq : 0 < q) (j : Fin q) :
    |Tangent.side k y j| ≤ Real.sqrt (Tangent.width q (v k) *
      r2 (Tangent.first k v y)) := by
  have hsq := Landau.Velocity.Walk.coord_sq (Tangent.side k y) j
  rw [normalized_side_r2 (k:=k) (v:=v) (y:=y) hq] at hsq
  exact Real.abs_le_sqrt hsq

end Trace29Tail
end
end Landau.Sharp
