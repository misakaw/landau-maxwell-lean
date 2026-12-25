module
public import Sharp.AxisBudget
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval
open Landau.Dynamics
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000


variable {d : ℕ} {ν : Curve d} {t a b : ℝ}

variable {δ A B : ℝ}


def lead (d : ℕ) (δ : ℝ) := ((d:ℝ)/order d)^2 * (3/(2*δ))
def bend (d : ℕ) (δ : ℝ) := ((d:ℝ)/order d)^2 * (1/δ-1/6)

private theorem chord {s u δ : ℝ} (hs : 0 < s) (hu : 0 < u) (he : s+u = 1)
    (hδ : 0 < δ) :
    3*s/(s+δ*u) - 5/2*s^2 ≤ 3*s/δ - (3/δ-1/2)*s^2 := by
  have hi : 0 < s+δ*u := by positivity
  field_simp
  rw [show u = 1-s by linarith only [he] ]
  have hh := mul_nonneg (mul_nonneg (sq_nonneg (1-δ)) hs.le)
    (show 0 ≤ 1-s by linarith only [he,hu])
  linarith only [hh]

theorem source_chord (hd : 2 ≤ d) (ht : 0 < t) (hδ : 0 < δ) :
    sourceBudget d δ t ≤ 2*lead d δ*scale t - 3*bend d δ*(scale t)^2 := by
  have hs := (scale_range ht).1
  have hu := Real.exp_pos (-2*t)
  have he : scale t+Real.exp (-2*t) = 1 := sub_add_cancel _ _
  have hf := chord hs hu he hδ
  have hnn : 0 ≤ 3*scale t/δ - (3/δ-1/2)*scale t^2 := by
    field_simp
    linarith only [mul_nonneg hδ.le (sq_nonneg (scale t)),
      mul_nonneg hs.le (show 0 ≤ 1-scale t by linarith only [he,hu])]
  have hR := thermalFactor_pos d t
  unfold sourceBudget
  rw [mul_assoc]
  refine le_trans (mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left hf (by positivity)).trans
      (mul_le_of_le_one_left hnn (thermal_square hd ht.le))) (sq_nonneg _)) ?_
  unfold lead bend
  exact le_of_eq (by ring)

theorem profile_le_one {A B x : ℝ} (hp : 0 < B) (h : A^2 ≤ 4*B) :
    A*x-B*x^2 ≤ 1 := by
  apply le_of_mul_le_mul_left _ hp
  linarith only [h,sq_nonneg (A-2*B*x)]

theorem bend_pos (hd : 2 ≤ d) (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    0 < bend d δ := by
  have hp : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hq := order_pos hd
  have hb : 0 < 1/δ-1/6 := by field_simp;linarith
  unfold bend
  positivity

theorem chord_discriminant (hd : 2 ≤ d) (hδ : 0 < δ)
    (he : 9*((d:ℝ)/order d)^2 ≤ 16*δ-(8/3)*δ^2) :
    lead d δ ^2 ≤ 4*bend d δ := by
  have hp : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hq := order_pos hd
  unfold lead bend
  field_simp at he ⊢
  linarith only [he]

#print axioms source_chord
#print axioms chord_discriminant

end
end Landau.Sharp
