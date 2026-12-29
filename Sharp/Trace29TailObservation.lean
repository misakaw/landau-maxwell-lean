module
public import Sharp.Trace29TailShadow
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
variable {q : ℕ} {k i : Fin (q+1)} {v x y : Space (q+1)}

theorem sqrt_r2_le_one_add (z : Space q) : Real.sqrt (r2 z) ≤ 1+r2 z := by
  exact (Real.sqrt_le_iff).mpr ⟨by linarith [r2_nonneg z], by nlinarith [r2_nonneg z]⟩

theorem ambient_side_coord (hq : 0 < q) (hi : i ≠ k) :
    |y i| ≤ Real.sqrt (Tangent.width q (v k)) *
      (1+r2 (Tangent.first k v y)) := by
  obtain ⟨j,hj⟩ := Fin.exists_succAbove_eq hi
  rw [← hj]
  have hs := normalized_side_coord (k:=k) (v:=v) (y:=y) hq j
  have hU := r2_nonneg (Tangent.first k v y)
  have hw := (Tangent.width_pos hq (v k)).le
  have hroot : Real.sqrt (Tangent.width q (v k) * r2 (Tangent.first k v y)) ≤
      Real.sqrt (Tangent.width q (v k)) * (1+r2 (Tangent.first k v y)) := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    · calc
        Tangent.width q (v k) * r2 (Tangent.first k v y) ≤
            Tangent.width q (v k) * (1+r2 (Tangent.first k v y))^2 := by
              gcongr
              nlinarith [hU]
        _ = (Real.sqrt (Tangent.width q (v k)) *
            (1+r2 (Tangent.first k v y)))^2 := by
              rw [mul_pow, Real.sq_sqrt hw]
  exact hs.trans hroot

end Trace29Tail
end
end Landau.Sharp
