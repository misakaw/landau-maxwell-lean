module

public import Landau.AppendixBlocks

@[expose] public section

/-! Appendix A, level 1. The triangular factors below use rational entries.
Each identity is checked by exact arithmetic on the real matrix entries. -/

namespace Landau.Plane
open Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7200000

theorem check_A1 : VerifiedBlock PA1.full 755631114758 := by
  let D : Fin 7 → ℝ := ![82, 56680/41, 26293691/56680, 31605567849/52587382, 7238871950/3511729761, 169987176571/65149847550, 755631114758/169987176571]
  let U : Matrix (Fin 7) (Fin 7) ℝ :=
    !![1, 55/41, 431/82, 101/82, -32/41, 3/82, 7/41;
       0, 1, -27723/56680, -15221/28340, 563/7085, -3629/28340, -979/5668;
       0, 0, 1, -8786946/26293691, 1593912/26293691, -700194/26293691, -7049650/26293691;
       0, 0, 0, 1, -1012697146/10535189283, 10207175557/31605567849, -321683228/3511729761;
       0, 0, 0, 0, 1, 19123117813/21716615850, -17036260989/7238871950;
       0, 0, 0, 0, 0, 1, -153024285789/169987176571;
       0, 0, 0, 0, 0, 0, 1]
  apply verifyBlock (U := U) (D := D)
  · ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal,Matrix.conjTranspose_apply,star_trivial]
    fin_cases i <;> fin_cases j <;>
      norm_num [Sym7.full,PA1,U,D,Fin.sum_univ_succ]
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [U,Matrix.of_apply]
  · intro i
    fin_cases i <;> norm_num [U]
  · intro i
    fin_cases i <;> norm_num [D]
  · norm_num [D,Fin.prod_univ_succ]

theorem check_B1 : VerifiedBlock PB1.full 15716 := by
  let D : Fin 3 → ℝ := ![684, 8375/684, 15716/8375]
  let U : Matrix (Fin 3) (Fin 3) ℝ :=
    !![1, -1807/684, -161/684;
       0, 1, 1141/8375;
       0, 0, 1]
  apply verifyBlock (U := U) (D := D)
  · ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal,Matrix.conjTranspose_apply,star_trivial]
    fin_cases i <;> fin_cases j <;>
      norm_num [Sym3.full,PB1,U,D,Fin.sum_univ_succ]
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [U,Matrix.of_apply]
  · intro i
    fin_cases i <;> norm_num [U]
  · intro i
    fin_cases i <;> norm_num [D]
  · norm_num [D,Fin.prod_univ_succ]

theorem check_C1 : VerifiedBlock PC1.full 238891809 := by
  let D : Fin 4 → ℝ := ![11850, 29465321/11850, 108336297/29465321, 79630603/36112099]
  let U : Matrix (Fin 4) (Fin 4) ℝ :=
    !![1, 11573/11850, 37/11850, 209/2370;
       0, 1, 32419999/29465321, 3524515/29465321;
       0, 0, 1, 4760968/36112099;
       0, 0, 0, 1]
  apply verifyBlock (U := U) (D := D)
  · ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal,Matrix.conjTranspose_apply,star_trivial]
    fin_cases i <;> fin_cases j <;>
      norm_num [Sym4.full,PC1,U,D,Fin.sum_univ_succ]
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [U,Matrix.of_apply]
  · intro i
    fin_cases i <;> norm_num [U]
  · intro i
    fin_cases i <;> norm_num [D]
  · norm_num [D,Fin.prod_univ_succ]

theorem check_D1 : VerifiedBlock PD1.full 15056 := by
  let D : Fin 4 → ℝ := ![50, 2538/25, 2699/2538, 7528/2699]
  let U : Matrix (Fin 4) (Fin 4) ℝ :=
    !![1, 209/25, 439/50, -17/10;
       0, 1, 1312/1269, -205/1269;
       0, 0, 1, 649/2699;
       0, 0, 0, 1]
  apply verifyBlock (U := U) (D := D)
  · ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal,Matrix.conjTranspose_apply,star_trivial]
    fin_cases i <;> fin_cases j <;>
      norm_num [Sym4.full,PD1,U,D,Fin.sum_univ_succ]
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [U,Matrix.of_apply]
  · intro i
    fin_cases i <;> norm_num [U]
  · intro i
    fin_cases i <;> norm_num [D]
  · norm_num [D,Fin.prod_univ_succ]

theorem check_E1 : VerifiedBlock PE1.full 801216 := by
  let D : Fin 2 → ℝ := ![1152, 1391/2]
  let U : Matrix (Fin 2) (Fin 2) ℝ :=
    !![1, 41/48;
       0, 1]
  apply verifyBlock (U := U) (D := D)
  · ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal,Matrix.conjTranspose_apply,star_trivial]
    fin_cases i <;> fin_cases j <;>
      norm_num [Sym2.full,PE1,U,D,Fin.sum_univ_succ]
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [U,Matrix.of_apply]
  · intro i
    fin_cases i <;> norm_num [U]
  · intro i
    fin_cases i <;> norm_num [D]
  · norm_num [D,Fin.prod_univ_succ]


end
end Landau.Plane
