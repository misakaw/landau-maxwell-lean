module

public import Landau.AppendixBlocks

@[expose] public section

/-! Appendix A, level 0. The triangular factors below use rational entries.
Each identity is checked by exact arithmetic on the real matrix entries. -/

namespace Landau.Plane
open Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7200000

theorem check_A0 : VerifiedBlock PA0.full 39967291863 := by
  let D : Fin 7 → ℝ := ![7, 1755/7, 145868/195, 51892985/145868, 242403078/51892985, 193511335/242403078, 4440810207/193511335]
  let U : Matrix (Fin 7) (Fin 7) ℝ :=
    !![1, -60/7, -6/7, 8/7, 3/7, 2/7, 3/7;
       0, 1, -127/585, -547/585, 4/39, -184/585, 67/585;
       0, 0, 1, -10537/145868, 2955/145868, -751/36467, 1151/72934;
       0, 0, 0, 1, -10690659/51892985, 3526116/10378597, -254590/10378597;
       0, 0, 0, 0, 1, 74882705/242403078, -636609745/242403078;
       0, 0, 0, 0, 0, 1, -200686523/193511335;
       0, 0, 0, 0, 0, 0, 1]
  apply verifyBlock (U := U) (D := D)
  · ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal,Matrix.conjTranspose_apply,star_trivial]
    fin_cases i <;> fin_cases j <;>
      norm_num [Sym7.full,PA0,U,D,Fin.sum_univ_succ]
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [U,Matrix.of_apply]
  · intro i
    fin_cases i <;> norm_num [U]
  · intro i
    fin_cases i <;> norm_num [D]
  · norm_num [D,Fin.prod_univ_succ]

theorem check_B0 : VerifiedBlock PB0.full 3476 := by
  let D : Fin 3 → ℝ := ![136, 5495/136, 3476/5495]
  let U : Matrix (Fin 3) (Fin 3) ℝ :=
    !![1, -451/136, -27/136;
       0, 1, -73/5495;
       0, 0, 1]
  apply verifyBlock (U := U) (D := D)
  · ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal,Matrix.conjTranspose_apply,star_trivial]
    fin_cases i <;> fin_cases j <;>
      norm_num [Sym3.full,PB0,U,D,Fin.sum_univ_succ]
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [U,Matrix.of_apply]
  · intro i
    fin_cases i <;> norm_num [U]
  · intro i
    fin_cases i <;> norm_num [D]
  · norm_num [D,Fin.prod_univ_succ]

theorem check_C0 : VerifiedBlock PC0.full 222899688 := by
  let D : Fin 4 → ℝ := ![8429, 8342704/8429, 5708419/521419, 27862461/11416838]
  let U : Matrix (Fin 4) (Fin 4) ℝ :=
    !![1, 8182/8429, -156/8429, 496/8429;
       0, 1, 2586499/2085676, 923267/8342704;
       0, 0, 1, -3455633/22833676;
       0, 0, 0, 1]
  apply verifyBlock (U := U) (D := D)
  · ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal,Matrix.conjTranspose_apply,star_trivial]
    fin_cases i <;> fin_cases j <;>
      norm_num [Sym4.full,PC0,U,D,Fin.sum_univ_succ]
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [U,Matrix.of_apply]
  · intro i
    fin_cases i <;> norm_num [U]
  · intro i
    fin_cases i <;> norm_num [D]
  · norm_num [D,Fin.prod_univ_succ]

theorem check_D0 : VerifiedBlock PD0.full 83524 := by
  let D : Fin 4 → ℝ := ![17, 1784/17, 8895/1784, 83524/8895]
  let U : Matrix (Fin 4) (Fin 4) ℝ :=
    !![1, 152/17, 156/17, -20/17;
       0, 1, 1737/1784, -139/1784;
       0, 0, 1, 6227/8895;
       0, 0, 0, 1]
  apply verifyBlock (U := U) (D := D)
  · ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal,Matrix.conjTranspose_apply,star_trivial]
    fin_cases i <;> fin_cases j <;>
      norm_num [Sym4.full,PD0,U,D,Fin.sum_univ_succ]
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [U,Matrix.of_apply]
  · intro i
    fin_cases i <;> norm_num [U]
  · intro i
    fin_cases i <;> norm_num [D]
  · norm_num [D,Fin.prod_univ_succ]

theorem check_E0 : VerifiedBlock PE0.full 1472 := by
  let D : Fin 2 → ℝ := ![576, 23/9]
  let U : Matrix (Fin 2) (Fin 2) ℝ :=
    !![1, 83/72;
       0, 1]
  apply verifyBlock (U := U) (D := D)
  · ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal,Matrix.conjTranspose_apply,star_trivial]
    fin_cases i <;> fin_cases j <;>
      norm_num [Sym2.full,PE0,U,D,Fin.sum_univ_succ]
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [U,Matrix.of_apply]
  · intro i
    fin_cases i <;> norm_num [U]
  · intro i
    fin_cases i <;> norm_num [D]
  · norm_num [D,Fin.prod_univ_succ]


end
end Landau.Plane
