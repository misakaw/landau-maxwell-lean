module
public import Sharp.TriLaw28Balance
public import Sharp.TriLaw28Bounds
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace TriLaw

private theorem coordinate_abs_le (k : Point) (i : Fin 3) :
    |k i| ≤ 1+r2 k := by
  have hi : (k i)^2 ≤ r2 k := by
    unfold r2
    exact Finset.single_le_sum (fun j _ => sq_nonneg (k j)) (Finset.mem_univ i)
  nlinarith [sq_abs (k i), hi]

theorem cosine_clip_backward_bound (k : Point) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : Point, Allowed M → ∀ n v,
      |Landau.Velocity.backward M (clip n (HighLaw28.cosineWave k)) v| ≤
        C*(1+r2 v) := by
  apply clip_backward_bound (HighLaw28.cosineWave k)
    (by unfold HighLaw28.cosineWave HighLaw28.phase; fun_prop)
    (fun v => Real.abs_cos_le_one _)
    (5*(1+r2 k)) (1+r2 k)
  · exact mul_nonneg (by norm_num) (by linarith [r2_nonneg k])
  · linarith [r2_nonneg k]
  · intro M hM v
    simpa using backward_cosine_growth M k hM v
  · intro i v
    rw [HighLaw28.D_cos_phase, abs_mul, abs_neg]
    calc
      abs (Real.sin (HighLaw28.phase k v))*abs (k i) ≤ 1*abs (k i) :=
        mul_le_mul_of_nonneg_right (Real.abs_sin_le_one _) (abs_nonneg _)
      _ ≤ 1+r2 k := by nlinarith [coordinate_abs_le k i]

theorem sine_clip_backward_bound (k : Point) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : Point, Allowed M → ∀ n v,
      |Landau.Velocity.backward M (clip n (HighLaw28.sineWave k)) v| ≤
        C*(1+r2 v) := by
  apply clip_backward_bound (HighLaw28.sineWave k)
    (by unfold HighLaw28.sineWave HighLaw28.phase; fun_prop)
    (fun v => Real.abs_sin_le_one _)
    (5*(1+r2 k)) (1+r2 k)
  · exact mul_nonneg (by norm_num) (by linarith [r2_nonneg k])
  · linarith [r2_nonneg k]
  · intro M hM v
    simpa using backward_sine_growth M k hM v
  · intro i v
    rw [HighLaw28.D_sin_phase, abs_mul]
    calc
      abs (Real.cos (HighLaw28.phase k v))*abs (k i) ≤ 1*abs (k i) :=
        mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (abs_nonneg _)
      _ ≤ 1+r2 k := by nlinarith [coordinate_abs_le k i]

end TriLaw
end
end Landau.Sharp
