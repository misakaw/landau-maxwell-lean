module
public import Sharp.Sway29Values
public import Landau.BVLimit
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped Matrix ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Sway
open Flex AngleMix
variable {d : ℕ}
variable {n : ℕ} {w : Fin n → ℝ}

variable {C : Fin n → (Mat d)}

namespace Proper

theorem smooth (h : Proper w C) (Y : Fin n → Space d) :
    ContDiff ℝ ∞ (law w C Y) := by
  unfold law density
  exact ContDiff.sum fun i _ => contDiff_const.mul ((h.regular Y).smooth i)

theorem integrable (h : Proper w C) (Y : Fin n → Space d) : Integrable (law w C Y) := by
  unfold law density kernel
  exact integrable_finsetSum Finset.univ (fun i _ => (normal_integrable (h.spd i) (Y i)).const_mul (w i))

theorem integral (h : Proper w C) (Y : Fin n → Space d) :
    (∫ X, law w C Y X) = 1 := by
  unfold law density kernel
  rw [integral_finsetSum _ (fun i _ => (normal_integrable (h.spd i) (Y i)).const_mul (w i))]
  simp only [integral_const_mul,fun i => normal_integral (h.spd i),mul_one,h.tot]

end Proper

variable {P : Mat d} {B : ℝ}

theorem gaussian_variation (hp : P.PosDef) (Y : Space d) (j : Fin d) :
    (∫ X : Space d, |score P Y X j * normal P Y X|) ≤ 1 + P⁻¹ j j := by
  have hn : Mean volume 1 (normal P Y) := ⟨normal_integrable hp Y,normal_integral hp Y⟩
  have hm := hn.add (score_mean_two hp Y j j)
  refine le_trans (integral_mono (score_mean_one hp Y j).integrable.abs hm.integrable ?_) hm.value.le
  intro X
  have ht := (normal_pos hp Y X).le
  dsimp only
  rw [abs_mul,abs_of_nonneg ht]
  have hu : |score P Y X j| ≤ 1 + score P Y X j * score P Y X j := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (score P Y X j-1),sq_nonneg (score P Y X j+1)]
  exact (mul_le_mul_of_nonneg_right hu ht).trans_eq (by ring)

theorem Proper.gradient (h : Proper w C) (Y : Fin n → Space d) (j : Fin d) :
    D j (law w C Y) = fun X => ∑ i, w i * D j (kernel C Y i) X := by
  funext X
  have hs (i : Fin n) : ContDiff ℝ ∞ (fun Z => w i * kernel C Y i Z) :=
    contDiff_const.mul ((h.regular Y).smooth i)
  unfold law density
  rw [D_sum j X Finset.univ (fun i Z => w i*kernel C Y i Z) (fun i _ => hs i)]
  apply Finset.sum_congr rfl
  intro i _
  rw [D_mul j X contDiff_const ((h.regular Y).smooth i),D_const,zero_mul,zero_add]

theorem Proper.normal_derivative (h : Proper w C) (Y : Fin n → Space d) (j : Fin d) (i : Fin n) :
    D j (kernel C Y i) = fun X => -(score (C i) (Y i) X j * normal (C i) (Y i) X) := by
  funext X
  rw [(h.regular Y).gradient,mul_comm]
  rfl

theorem Proper.bv (h : Proper w C) (Y : Fin n → Space d)
    (hb : ∀ i j, (C i)⁻¹ j j ≤ B) : BVBound (law w C Y) (1+B) := by
  have hc (j : Fin d) (i : Fin n) : Integrable (D j (kernel C Y i)) := by
    rw [h.normal_derivative]
    exact (score_mean_one (h.spd i) (Y i) j).integrable.neg
  have hi (j : Fin d) : Integrable (D j (law w C Y)) := by
    rw [h.gradient]
    exact integrable_finsetSum _ fun i _ => (hc j i).const_mul _
  refine ⟨⟨h.integrable Y,fun X => (h.pos Y X).le⟩,h.smooth Y,(h.integral Y).le,hi,?_⟩
  intro j
  have ht (i : Fin n) := (hc j i).abs.const_mul (w i)
  apply le_trans (b:=∫ X, ∑ i, w i * |D j (kernel C Y i) X|)
  · apply integral_mono (hi j).abs (integrable_finsetSum _ fun i _ => ht i)
    intro X
    rw [h.gradient]
    exact (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl
      (fun i _ => by rw [abs_mul,abs_of_nonneg (h.wt i)]))
  rw [integral_finsetSum _ (fun i _ => ht i)]
  simp only [integral_const_mul,h.normal_derivative,abs_neg]
  have hx (i : Fin n) := (gaussian_variation (h.spd i) (Y i) j).trans
    (add_le_add le_rfl (hb i j))
  exact (Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hx i) (h.wt i))).trans_eq
    (by rw [← Finset.sum_mul,h.tot,one_mul])

#print axioms Proper.bv

end Sway
end
end Landau.Sharp
