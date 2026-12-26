module
public import Sharp.AxialForcing
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Axial

variable {q R T x P Q α : ℝ}

theorem delta_lt (hq : 0 < q) (hs : 0 < s x) (hC : 0 < cap q R x) (hE : 0 < 1-R)
    (ha : 0 < low q R x) (hb : 0 < high q R x)
    (h0 : 0 < α) (h1 : α < 1) (h : 0 < delta q R T x P Q α) :
    U q R T x * P / α + q^2 * V q R T x * Q / (1-α) < L q R x ^ 2 := by
  have hα := sub_pos.mpr h1
  have he : delta q R T x P Q α =
      (L q R x ^ 2 - (U q R T x * P / α + q^2 * V q R T x * Q / (1-α))) *
      ((s x * cap q R x * (1-R))^2 * low q R x * high q R x) := by
    simp only [delta, U, V, gap_eq hs hC hE]
    field_simp
  rw [he] at h
  exact sub_pos.mp (pos_of_mul_pos_left h (by positivity))

end Axial

end
end Landau.Sharp
