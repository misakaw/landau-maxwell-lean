module

public import Landau.Gamma
public import Landau.VelocitySphere

@[expose] public section

/-! Cartesian, mixed and angular contributions to the iterated carré du champ. -/

namespace Landau.Velocity
open Angular
open scoped ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000

variable {d : ℕ} {u : Space d → ℝ} (i j k l : Fin d) (x : Space d)

def correction (u : Space d → ℝ) (x : Space d) (i j : Fin d) :=
  (D j u x)^2 - (D i u x)^2 -
  2*D j u x * D i (rot i j u) x - 2*D i u x * D j (rot i j u) x +
  2*rot i j u x * D i (D j u) x

theorem second_cartesian (hu : ContDiff ℝ ∞ u) :
    secondTerm u x (.inl i) (.inl j) = (D i (D j u) x)^2 := by
  dsimp [secondTerm,X,direction,Direction.act]
  rw [show D i (D j u) = D j (D i u) from funext (fun y => D_comm i j y hu),
    D_comm j i x (smooth_D i hu)]
  ring

theorem shift_spin_comm (hu : ContDiff ℝ ∞ u) :
    D k (D k (rot i j u)) x - rot i j (D k (D k u)) x =
      2 * ((if k = i then 1 else 0 : ℝ)*D k (D j u) x -
        (if k = j then 1 else 0 : ℝ)*D k (D i u) x) := by
  rw [show D k (rot i j u) = _ from funext (fun y => D_rot i j k y hu)]
  simp (disch := fun_prop) only [D_sub,D_add,D_mul,D_const,zero_mul,zero_add]
  rw [D_rot i j k x (smooth_D k hu),D_comm j k x hu,D_comm i k x hu]
  ring

theorem spin_shift_comm (hu : ContDiff ℝ ∞ u) :
    rot i j (rot i j (D k u)) x - D k (rot i j (rot i j u)) x =
      -(if k = i then 1 else 0 : ℝ)*(rot i j (D j u) x + D j (rot i j u) x) +
       (if k = j then 1 else 0 : ℝ)*(rot i j (D i u) x + D i (rot i j u) x) := by
  rw [show rot i j (D k u) = _ from funext (fun y => spin_D i j k hu y)]
  simp (disch := fun_prop) only [rot_sub,rot_add,rot_const_mul]
  rw [D_rot i j k x (smooth_rot i j hu)]
  ring

/-- The sign of the last term is reversed between the two axes. -/
theorem second_mixed (hu : ContDiff ℝ ∞ u) :
    secondTerm u x (.inl k) (.inr (i,j)) + secondTerm u x (.inr (i,j)) (.inl k) =
    2*(D k (rot i j u) x)^2 +
      ((if k = i then 1 else 0 : ℝ) - (if k = j then 1 else 0 : ℝ))*correction u x i j := by
  dsimp [secondTerm,X,direction,Direction.act]
  rw [shift_spin_comm i j k x hu,spin_shift_comm i j k x hu]
  simp only [spin_D _ _ _ hu,correction]
  by_cases hij : i = j
  · subst j
    simp
    ring
  by_cases hki : k = i
  · subst k
    simp [hij,Ne.symm hij]
    ring
  by_cases hkj : k = j
  · subst k
    simp [hij,Ne.symm hij,D_comm j i x hu]
    ring
  simp [hki,hkj]
  ring

theorem second_spins (hu : ContDiff ℝ ∞ u) :
    half (fun k l => half (fun i j => secondTerm u x (.inr (i,j)) (.inr (k,l)))) =
      Rotation.N u x := by
  unfold Rotation.N
  refine half_congr fun a b => ?_
  dsimp [secondTerm,X,direction,Direction.act]
  rw [half_add,half_mul,casimir a b x hu,mul_zero,add_zero]

variable (M : Fin d → ℝ)

theorem mixed_sum (hu : ContDiff ℝ ∞ u) :
    (∑ k, M k * (secondTerm u x (.inl k) (.inr (i,j)) +
      secondTerm u x (.inr (i,j)) (.inl k))) =
    2*(∑ k, M k*(D k (rot i j u) x)^2) + (M i-M j)*correction u x i j := by
  simp_rw [fun k => second_mixed i j k x hu]
  simp only [mul_add,Finset.sum_add_distrib,mul_sub,sub_mul,← mul_assoc]
  simp only [mul_ite,mul_one,mul_zero,← Finset.sum_mul,Finset.sum_sub_distrib,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  simp only [Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring

end
end Landau.Velocity
