module
public import Sharp.ShiftPower28
public import Sharp.ShiftKernel28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Shift

open Landau.Dynamics Landau.Velocity.Atom


variable {q : ℝ} (n v : Space d)

theorem weight_pos (hq : 0 < q) : 0 < weightK q n :=
  gauss_pos _ (by positivity)

private theorem factor {x y z w : ℝ} (hx : |x| ≤ y) (hz : |z| ≤ w) :
    |x*z| ≤ y*w := by
  rw [abs_mul]
  exact mul_le_mul hx hz (abs_nonneg _) ((abs_nonneg _).trans hx)

theorem density_minor (hq : 0 < q) :
    |(densityJet q n v).first| ≤ 1 * (weightK q n * size n v ^ 2) ∧
    |(densityJet q n v).second| ≤ 1 * (weightK q n * size n v ^ 4) := by
  have hw := weight_pos n hq
  constructor
  · simp only [densityJet, abs_mul,abs_of_pos hw,one_mul]
    exact (mul_le_mul_of_nonneg_right (size_dot n v) hw.le).trans_eq (mul_comm _ _)
  · simp only [densityJet, abs_mul,abs_of_pos hw,one_mul]
    exact (mul_le_mul_of_nonneg_right (size_second n v) hw.le).trans_eq (mul_comm _ _)

structure Minor (u : Jet) (g l : ℝ) : Prop where
  val : |u.val| ≤ 4 * (g * l ^ 1)
  first : |u.first| ≤ 4 * (g * l ^ 3)
  second : |u.second| ≤ 4 * (g * l ^ 5)

theorem coord_minor (hq : 0 < q) (ha : |a| ≤ size n v) (hb : |b| ≤ size n v) :
    Minor (coordJet q n v a b) (weightK q n) (size n v) := by
  have hw := weight_pos n hq
  have hl := size_ge n v
  have hl₀ : 0 < size n v := zero_lt_one.trans_le hl
  have hw' : |(densityJet q n v).val| ≤ weightK q n := (abs_of_pos hw).le
  have hg := density_minor n v hq
  have hb₃ : |b| ≤ size n v ^ 3 := hb.trans (le_self_pow₀ hl (by decide))
  refine ⟨(factor ha hw').trans ?_,?_,?_⟩
  · nlinarith only [mul_pos hw hl₀]
  · change |b*(densityJet q n v).val + a*(densityJet q n v).first| ≤ _
    refine (abs_add_le _ _).trans ((add_le_add (factor hb₃ hw') (factor ha hg.1)).trans ?_)
    nlinarith only [mul_pos hw (pow_pos hl₀ 3)]
  · change |0 * (densityJet q n v).val + 2*b*(densityJet q n v).first +
      a*(densityJet q n v).second| ≤ _
    rw [zero_mul,zero_add]
    refine (abs_add_le _ _).trans ((add_le_add
      (factor (factor (show |(2:ℝ)| ≤ 2 by norm_num) hb₃) hg.1) (factor ha hg.2)).trans ?_)
    nlinarith only [mul_pos hw (pow_pos hl₀ 5)]

theorem speed_minor (hq : 0 < q) (i : Fin d) :
    Minor (speedJet q n v i) (weightK q n) (size n v) :=
  coord_minor n v hq (size_coord n v i).2
    (by rw [abs_zero]; exact zero_le_one.trans (size_ge n v))

theorem score_minor (hq : 0 < q) (i : Fin d) :
    Minor (scoreJet q n v i) (weightK q n) (size n v) :=
  coord_minor n v hq (by rw [abs_neg]; exact (size_coord n v i).1) (size_coord n v i).2

#print axioms speed_minor
#print axioms score_minor

end Shift

end
end Landau.Sharp
