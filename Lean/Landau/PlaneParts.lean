module

public import Landau.Regular

@[expose] public section

/-!
# Weighted planar integration identities

All terms are integrals of actual functions. In the determinant and
commutator computations the two divergences are subtracted on a common
compact support before taking the limit.
-/

namespace Landau.Velocity.Regular
open MeasureTheory
open scoped ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000

variable {d : ℕ} {u : Space d → ℝ} [IsProbabilityMeasure (law u)]
  (h : Regular u) (i j k : Fin d)
include h

theorem rot_coord :
    bracket u (fun _ => 1) (rot i j (rot i j u)) =
      bracket u (fun x => x i) (D j (rot i j u)) -
        bracket u (fun x => x j) (D i (rot i j u)) := by
  apply (mean_pair (memLp_const 1) (h.second i j i j)).eq
    ((mean_pair (h.velocity i) (h.grad i j j)).sub (mean_pair (h.velocity j) (h.grad i j i)))
  intro x
  rw [one_mul]
  rfl

theorem velocity_F (l : Fin d) (hkl : k ≠ l) :
    bracket u (fun x => x l) (D k (rot i j u)) +
    bracket u (fun x => x l) (fun x => D k u x * rot i j u x) = 0 := by
  have hv : ContDiff ℝ ∞ (fun x : Space d => x l) := by fun_prop
  have hi : Integrable (fun x => x l * rot i j u x) (law u) :=
    (h.velocity l).integrable_mul (h.spin i j)
  apply ((mean_pair (h.velocity l) (h.grad i j k)).add
    (mean_pair (h.velocity l) (h.pF i j k))).cancelled h.smooth
    (cartesian k h.smooth (hv.mul (smooth_rot i j h.smooth)) hi)
  intro x
  rw [D_mul k x hv (smooth_rot i j h.smooth),D_coord,ite_eq_right hkl]
  ring

theorem cube_score :
    3 * bracket u (D i (D i u)) (fun x => (D i u x)^2) +
      energy u (fun x => (D i u x)^2) = 0 := by
  rw [energy_eq]
  exact (Direction.shift i).fourth_identity h.smooth (h.score i) (h.hess i i)

theorem cube_spin :
    3 * bracket u (rot i j (rot i j u)) (fun x => (rot i j u x)^2) +
      energy u (fun x => (rot i j u x)^2) = 0 := by
  rw [energy_eq]
  exact (Direction.spin i j).fourth_identity h.smooth (h.spin i j) (h.second i j i j)

theorem cross_score :
    bracket u (D i (D i u)) (fun x => (D j u x)^2) +
      2 * bracket u (D i (D j u)) (fun x => D i u x * D j u x) +
      energy u (fun x => D i u x * D j u x) = 0 := by
  have hp := smooth_D i h.smooth
  have hq := smooth_D j h.smooth
  have hi : Integrable (fun x => D i u x * (D j u x)^2) (law u) :=
    (h.score i).integrable_mul (h.p_sq j)
  apply (((mean_pair (h.hess i i) (h.p_sq j)).add
    ((mean_pair (h.hess i j) (h.pp i j)).scale 2)).add
    (mean_pair (h.pp i j) (h.pp i j))).cancelled h.smooth
      (cartesian i h.smooth (hp.mul (hq.pow 2)) hi)
  intro x
  rw [D_mul i x hp (hq.pow 2),D_pow i x hq]
  norm_num
  ring

theorem score_F :
    bracket u (D k (D k u)) (fun x => (rot i j u x)^2) +
      2 * bracket u (D k (rot i j u)) (fun x => D k u x * rot i j u x) +
      energy u (fun x => D k u x * rot i j u x) = 0 := by
  have hp := smooth_D k h.smooth
  have hF := smooth_rot i j h.smooth
  have hi : Integrable (fun x => D k u x * (rot i j u x)^2) (law u) :=
    (h.score k).integrable_mul (h.F_sq i j)
  apply (((mean_pair (h.hess k k) (h.F_sq i j)).add
    ((mean_pair (h.grad i j k) (h.pF i j k)).scale 2)).add
    (mean_pair (h.pF i j k) (h.pF i j k))).cancelled h.smooth
      (cartesian k h.smooth (hp.mul (hF.pow 2)) hi)
  intro x
  rw [D_mul k x hp (hF.pow 2),D_pow k x hF]
  norm_num
  ring

theorem omega_score1 (hij : i ≠ j) :
    bracket u (rot i j (rot i j u)) (fun x => (D i u x)^2) +
      2 * bracket u (D i (rot i j u)) (fun x => D i u x * rot i j u x) -
      2 * bracket u (rot i j u) (fun x => D i u x * D j u x) +
      energy u (fun x => D i u x * rot i j u x) = 0 := by
  have hp := smooth_D i h.smooth
  have hF := smooth_rot i j h.smooth
  apply ((((mean_pair (h.second i j i j) (h.p_sq i)).add
    ((mean_pair (h.grad i j i) (h.pF i j i)).scale 2)).sub
    ((mean_pair (h.spin i j) (h.pp i j)).scale 2)).add
    (mean_pair (h.pF i j i) (h.pF i j i))).cancelled h.smooth
      (rotation i j h.smooth ((hp.mul hp).mul hF))
  intro x
  rw [rot_mul i j x (hp.mul hp) hF,rot_mul i j x hp hp,spin_D i j i h.smooth x]
  simp [hij]
  ring

theorem omega_score2 (hij : i ≠ j) :
    bracket u (rot i j (rot i j u)) (fun x => (D j u x)^2) +
      2 * bracket u (D j (rot i j u)) (fun x => D j u x * rot i j u x) +
      2 * bracket u (rot i j u) (fun x => D i u x * D j u x) +
      energy u (fun x => D j u x * rot i j u x) = 0 := by
  have hp := smooth_D j h.smooth
  have hF := smooth_rot i j h.smooth
  apply ((((mean_pair (h.second i j i j) (h.p_sq j)).add
    ((mean_pair (h.grad i j j) (h.pF i j j)).scale 2)).add
    ((mean_pair (h.spin i j) (h.pp i j)).scale 2)).add
    (mean_pair (h.pF i j j) (h.pF i j j))).cancelled h.smooth
      (rotation i j h.smooth ((hp.mul hp).mul hF))
  intro x
  rw [rot_mul i j x (hp.mul hp) hF,rot_mul i j x hp hp,spin_D i j j h.smooth x]
  simp [Ne.symm hij]
  ring

theorem determinant :
    bracket u (D i (D i u)) (D j (D j u)) - energy u (D i (D j u)) +
      bracket u (D j (D j u)) (fun x => (D i u x)^2) -
      bracket u (D i (D j u)) (fun x => D i u x * D j u x) = 0 := by
  have hp := smooth_D i h.smooth
  have hq := smooth_D j h.smooth
  have hl := cartesian i h.smooth (hp.mul (smooth_D j hq))
    ((h.score i).integrable_mul (h.hess j j))
  have hr := cartesian j h.smooth (hp.mul (smooth_D i hq))
    ((h.score i).integrable_mul (h.hess i j))
  apply ((((mean_pair (h.hess i i) (h.hess j j)).sub
    (mean_pair (h.hess i j) (h.hess i j))).add
    (mean_pair (h.hess j j) (h.p_sq i))).sub
    (mean_pair (h.hess i j) (h.pp i j))).cancelled h.smooth (hl.sub hr)
  intro x
  rw [D_mul i x hp (smooth_D j hq),D_mul j x hp (smooth_D i hq),
    D_comm i j x hq,D_comm j i x h.smooth]
  ring

theorem mixed_commutator (l : Fin d) (s : ℝ) (hij : i ≠ j)
    (hc : (k = i ∧ l = j ∧ s = 1) ∨ (k = j ∧ l = i ∧ s = -1)) :
    bracket u (D k (D k u)) (rot i j (rot i j u)) +
      bracket u (rot i j (rot i j u)) (fun x => (D k u x)^2) +
      (bracket u (D k (D k u)) (fun x => (rot i j u x)^2) +
        energy u (fun x => D k u x * rot i j u x))/2 -
      energy u (D k (rot i j u)) +
      s * (bracket u (D l u) (D k (rot i j u)) +
        bracket u (D k u) (D l (rot i j u))) = 0 := by
  have hp := smooth_D k h.smooth
  have hF := smooth_rot i j h.smooth
  have hω := smooth_rot i j hF
  have hB : ContDiff ℝ ∞ (fun x => rot i j (rot i j u) x + (1/2)*(rot i j u x)^2) :=
    hω.add (contDiff_const.mul (hF.pow 2))
  have hm : MemLp (fun x => rot i j (rot i j u) x + (1/2)*(rot i j u x)^2) 2 (law u) :=
    (h.second i j i j).add ((h.F_sq i j).const_mul (1/2))
  have hl := cartesian k h.smooth (hp.mul hB) ((h.score k).integrable_mul hm)
  have hr := rotation i j h.smooth (hp.mul (smooth_D k hF))
  have hsum :=
    (((((mean_pair (h.hess k k) (h.second i j i j)).add
      (mean_pair (h.second i j i j) (h.p_sq k))).add
      (((mean_pair (h.hess k k) (h.F_sq i j)).add
        (mean_pair (h.pF i j k) (h.pF i j k))).div 2)).sub
      (mean_pair (h.grad i j k) (h.grad i j k))).add
      (((mean_pair (h.score l) (h.grad i j k)).add
        (mean_pair (h.score k) (h.grad i j l))).scale s))
  apply hsum.cancelled h.smooth (hl.sub hr)
  intro x
  rw [D_mul k x hp hB,D_add k x hω (contDiff_const.mul (hF.pow 2)),
    D_mul k x contDiff_const (hF.pow 2),D_const,D_pow k x hF,
    rot_mul i j x hp (smooth_D k hF),D_rot i j k x hF,spin_D i j k h.smooth x]
  rcases hc with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;>
    simp [hij,Ne.symm hij] <;> ring

end
end Landau.Velocity.Regular
