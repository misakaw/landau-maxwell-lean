module

public import Landau.AppendixBlocks

@[expose] public section

/-! Appendix A, level 2. The triangular factors below use rational entries.
Each identity is checked by exact arithmetic on the real matrix entries. -/

namespace Landau.Plane
open Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7200000

theorem check_A2 : VerifiedBlock PA2.full 979365699 := by
  let D : Fin 7 → ℝ := ![192, 36189/64, 24646199/12063, 2247166765/221815791, 638011976/2247166765, 589045075/638011976, 979365699/589045075]
  let U : Matrix (Fin 7) (Fin 7) ℝ :=
    !![1, 47/64, 223/192, 25/24, -1/4, 25/192, 7/48;
       0, 1, -13051/12063, -28856/36189, 1904/12063, -1757/12063, -4172/12063;
       0, 0, 1, -1726153/24646199, -2264106/24646199, -1171816/24646199, 3786569/24646199;
       0, 0, 0, 1, -439215672/2247166765, 107353149/2247166765, 83511570/449433353;
       0, 0, 0, 0, 1, -1302878797/638011976, 160186035/638011976;
       0, 0, 0, 0, 0, 1, -95545949/589045075;
       0, 0, 0, 0, 0, 0, 1]
  apply verifyBlock (U := U) (D := D)
  · ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal,Matrix.conjTranspose_apply,star_trivial]
    fin_cases i <;> fin_cases j <;>
      norm_num [Sym7.full,PA2,U,D,Fin.sum_univ_succ]
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [U,Matrix.of_apply]
  · intro i
    fin_cases i <;> norm_num [U]
  · intro i
    fin_cases i <;> norm_num [D]
  · norm_num [D,Fin.prod_univ_succ]

theorem check_B2 : VerifiedBlock PB2.full 17424 := by
  let D : Fin 3 → ℝ := ![748, 1624/187, 1089/406]
  let U : Matrix (Fin 3) (Fin 3) ℝ :=
    !![1, -419/187, -47/187;
       0, 1, 71/812;
       0, 0, 1]
  apply verifyBlock (U := U) (D := D)
  · ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal,Matrix.conjTranspose_apply,star_trivial]
    fin_cases i <;> fin_cases j <;>
      norm_num [Sym3.full,PB2,U,D,Fin.sum_univ_succ]
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [U,Matrix.of_apply]
  · intro i
    fin_cases i <;> norm_num [U]
  · intro i
    fin_cases i <;> norm_num [D]
  · norm_num [D,Fin.prod_univ_succ]

theorem check_C2 : VerifiedBlock PC2.full 23983096 := by
  let D : Fin 4 → ℝ := ![4004, 7120363/4004, 23085812/7120363, 5995774/5771453]
  let U : Matrix (Fin 4) (Fin 4) ℝ :=
    !![1, 3867/4004, 115/2002, 271/2002;
       0, 1, 7178650/7120363, 574754/7120363;
       0, 0, 1, 260117/5771453;
       0, 0, 0, 1]
  apply verifyBlock (U := U) (D := D)
  · ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal,Matrix.conjTranspose_apply,star_trivial]
    fin_cases i <;> fin_cases j <;>
      norm_num [Sym4.full,PC2,U,D,Fin.sum_univ_succ]
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [U,Matrix.of_apply]
  · intro i
    fin_cases i <;> norm_num [U]
  · intro i
    fin_cases i <;> norm_num [D]
  · norm_num [D,Fin.prod_univ_succ]

theorem check_D2 : VerifiedBlock PD2.full 99261 := by
  let D : Fin 4 → ℝ := ![35, 613/7, 16751/3065, 99261/16751]
  let U : Matrix (Fin 4) (Fin 4) ℝ :=
    !![1, 53/7, 254/35, -58/35;
       0, 1, 545/613, -118/613;
       0, 0, 1, 21153/16751;
       0, 0, 0, 1]
  apply verifyBlock (U := U) (D := D)
  · ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal,Matrix.conjTranspose_apply,star_trivial]
    fin_cases i <;> fin_cases j <;>
      norm_num [Sym4.full,PD2,U,D,Fin.sum_univ_succ]
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [U,Matrix.of_apply]
  · intro i
    fin_cases i <;> norm_num [U]
  · intro i
    fin_cases i <;> norm_num [D]
  · norm_num [D,Fin.prod_univ_succ]

theorem check_E2 : VerifiedBlock PE2.full 1280 := by
  let D : Fin 2 → ℝ := ![576, 20/9]
  let U : Matrix (Fin 2) (Fin 2) ℝ :=
    !![1, 5/9;
       0, 1]
  apply verifyBlock (U := U) (D := D)
  · ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal,Matrix.conjTranspose_apply,star_trivial]
    fin_cases i <;> fin_cases j <;>
      norm_num [Sym2.full,PE2,U,D,Fin.sum_univ_succ]
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [U,Matrix.of_apply]
  · intro i
    fin_cases i <;> norm_num [U]
  · intro i
    fin_cases i <;> norm_num [D]
  · norm_num [D,Fin.prod_univ_succ]


end
end Landau.Plane
