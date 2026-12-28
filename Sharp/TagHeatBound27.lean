module
public import Sharp.TagHeatDerivative27
public import Sharp.TagHeatSpin27
public import Landau.Conservation
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000

variable {d : ℕ} {φ : Space d → ℝ}
private theorem compact_continuous_abs_bound {f : Space d → ℝ}
    (hc : HasCompactSupport f) (hf : Continuous f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |f x| ≤ C := by
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hf
  refine ⟨C, ?_, ?_⟩
  · have h := hC (0 : Space d)
    have hn := norm_nonneg (f 0)
    linarith
  · intro x
    simpa only [Real.norm_eq_abs] using hC x

theorem tag_backward_translate_bound (hd : 2 ≤ d) (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (K : ℝ) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : Fin d → ℝ), (∀ i, |M i| ≤ K) →
      ∀ r : ℝ, |r| ≤ 1 → ∀ x z,
        |Landau.Velocity.backward M (fun u => φ (u + r • z)) x| ≤ C * (1 + r2 z) := by
  have hB1 : ∀ i, ∃ B : ℝ, 0 ≤ B ∧ ∀ u, |D i φ u| ≤ B := by
    intro i
    exact compact_continuous_abs_bound (hc.fderiv_apply ℝ (e i))
      (smooth_D i hφ).continuous
  choose B1 hB1 using hB1
  have hB1r : ∀ i, ∃ B : ℝ, 0 ≤ B ∧ ∀ u, |r2 u * D i φ u| ≤ B := by
    intro i
    have hci : HasCompactSupport (D i φ) := hc.fderiv_apply ℝ (e i)
    have hcomp : HasCompactSupport (fun u => r2 u * D i φ u) := by
      have h := hci.mul_left (f := fun u => r2 u)
      have heq : (fun u => r2 u) * (fun u => D i φ u) =
          (fun u => r2 u * D i φ u) := by
        funext u
        rfl
      simpa only [heq] using h
    exact compact_continuous_abs_bound hcomp (smooth_r2.continuous.mul
      (smooth_D i hφ).continuous)
  choose B1r hB1r using hB1r
  have hB2 : ∀ i j, ∃ B : ℝ, 0 ≤ B ∧ ∀ u, |D i (D j φ) u| ≤ B := by
    intro i j
    exact compact_continuous_abs_bound ((hc.fderiv_apply ℝ (e j)).fderiv_apply ℝ (e i))
      (smooth_D i (smooth_D j hφ)).continuous
  choose B2 hB2 using hB2
  have hB2r : ∀ i j, ∃ B : ℝ, 0 ≤ B ∧ ∀ u,
      |r2 u * D i (D j φ) u| ≤ B := by
    intro i j
    have hci : HasCompactSupport (D i (D j φ)) :=
      (hc.fderiv_apply ℝ (e j)).fderiv_apply ℝ (e i)
    have hcomp : HasCompactSupport (fun u => r2 u * D i (D j φ) u) := by
      have h := hci.mul_left (f := fun u => r2 u)
      have heq : (fun u => r2 u) * (fun u => D i (D j φ) u) =
          (fun u => r2 u * D i (D j φ) u) := by
        funext u
        rfl
      simpa only [heq] using h
    exact compact_continuous_abs_bound hcomp (smooth_r2.continuous.mul
      (smooth_D i (smooth_D j hφ)).continuous)
  choose B2r hB2r using hB2r
  let C0 : ℝ :=
    (∑ i, K * B2 i i) + (∑ i, ∑ j, 4 * B2r i j) +
      2 * (∑ i, B1 i) + 4 * (∑ i, B1r i)
  let C1 : ℝ := (∑ i, ∑ j, 4 * B2 i j) + 4 * (∑ i, B1 i)
  have hC0 : 0 ≤ C0 := by
    dsimp [C0]
    apply add_nonneg
    · apply add_nonneg
      · apply add_nonneg
        · apply Finset.sum_nonneg
          intro i hi
          exact mul_nonneg hK (hB2 i i).1
        · apply Finset.sum_nonneg
          intro i hi
          apply Finset.sum_nonneg
          intro j hj
          exact mul_nonneg (by norm_num) ((hB2r i j).1)
      · apply mul_nonneg
        · norm_num
        · apply Finset.sum_nonneg
          intro i hi
          exact (hB1 i).1
    · apply mul_nonneg
      · norm_num
      · apply Finset.sum_nonneg
        intro i hi
        exact (hB1r i).1
  have hC1 : 0 ≤ C1 := by
    dsimp [C1]
    apply add_nonneg
    · apply Finset.sum_nonneg
      intro i hi
      apply Finset.sum_nonneg
      intro j hj
      exact mul_nonneg (by norm_num) ((hB2 i j).1)
    · apply mul_nonneg
      · norm_num
      · apply Finset.sum_nonneg
        intro i hi
        exact (hB1 i).1
  refine ⟨C0 + C1, add_nonneg hC0 hC1, ?_⟩
  intro M hM r hr x z
  let shifted : Space d → ℝ := fun u => φ (u + r • z)
  have hshift : ContDiff ℝ ∞ shifted := by
    dsimp [shifted]
    fun_prop
  have hD (i : Fin d) : D i shifted = fun u => D i φ (u + r • z) := by
    exact tag_D_shift hφ (r • z) i
  have hDD (i j : Fin d) : D i (D j shifted) =
      fun u => D i (D j φ) (u + r • z) := by
    calc
      D i (D j shifted) = D i (fun u => D j φ (u + r • z)) := by
        rw [hD j]
      _ = fun u => D i (D j φ) (u + r • z) :=
        tag_D_shift (smooth_D j hφ) (r • z) i
  let y : Space d := x + r • z
  have hxy : x = y - r • z := by
    dsimp [y]
    abel
  have hr2 : r ^ 2 ≤ 1 := by
    have hmul : 0 ≤ (1 - |r|) * (1 + |r|) :=
      mul_nonneg (by linarith [hr]) (by positivity)
    nlinarith [sq_abs r, hr]
  have hr2x : r2 x ≤ 2 * (r2 y + r2 z) := by
    rw [hxy]
    calc
      r2 (y - r • z) ≤ 2 * (r2 y + r2 (r • z)) :=
        Conservation.r2_sub_bound y (r • z)
      _ = 2 * (r2 y + r ^ 2 * r2 z) := by rw [r2_smul]
      _ ≤ 2 * (r2 y + r2 z) := by nlinarith [r2_nonneg z]
  have hcoord (i : Fin d) : |x i| ≤ 1 + r2 x := by
    have hs := coord_sq x i
    have hs' : (|x i|) ^ 2 ≤ r2 x := by simpa only [sq_abs] using hs
    by_cases hsmall : |x i| ≤ 1
    · linarith [r2_nonneg x]
    · have hone : 1 ≤ |x i| := le_of_not_ge hsmall
      have hmul : 0 ≤ |x i| * (|x i| - 1) :=
        mul_nonneg (abs_nonneg _) (by linarith)
      nlinarith [hs']
  have hfirst (i : Fin d) :
      |x i| * |D i φ y| ≤ B1 i + 2 * B1r i + 2 * B1 i * r2 z := by
    have h1 := (hB1 i).2 y
    have h1r := (hB1r i).2 y
    have h1r' : r2 y * |D i φ y| ≤ B1r i := by
      simpa only [abs_mul, abs_of_nonneg (r2_nonneg y)] using h1r
    calc
      |x i| * |D i φ y| ≤ (1 + r2 x) * |D i φ y| :=
        mul_le_mul_of_nonneg_right (hcoord i) (abs_nonneg _)
      _ ≤ (1 + 2 * (r2 y + r2 z)) * |D i φ y| := by
        exact mul_le_mul_of_nonneg_right (add_le_add_right hr2x 1) (abs_nonneg _)
      _ = |D i φ y| + 2 * r2 y * |D i φ y| + 2 * r2 z * |D i φ y| := by ring
      _ ≤ B1 i + 2 * B1r i + 2 * B1 i * r2 z := by
        have hlast := mul_le_mul_of_nonneg_right h1 (r2_nonneg z)
        nlinarith [h1, h1r', hlast]
  have hsecond (i j : Fin d) :
      |tensor x i j| * |D i (D j φ) y| ≤
        4 * B2r i j + 4 * B2 i j * r2 z := by
    have h2 := (hB2 i j).2 y
    have h2r := (hB2r i j).2 y
    have h2r' : r2 y * |D i (D j φ) y| ≤ B2r i j := by
      simpa only [abs_mul, abs_of_nonneg (r2_nonneg y)] using h2r
    calc
      |tensor x i j| * |D i (D j φ) y| ≤ 2 * r2 x * |D i (D j φ) y| :=
        mul_le_mul_of_nonneg_right (Conservation.tensor_bound hd x i j) (abs_nonneg _)
      _ ≤ 4 * (r2 y + r2 z) * |D i (D j φ) y| := by
        exact mul_le_mul_of_nonneg_right (by nlinarith [hr2x]) (abs_nonneg _)
      _ = 4 * r2 y * |D i (D j φ) y| + 4 * r2 z * |D i (D j φ) y| := by ring
      _ ≤ 4 * B2r i j + 4 * B2 i j * r2 z := by
        have hlast := mul_le_mul_of_nonneg_right h2 (r2_nonneg z)
        nlinarith [h2r', hlast]
  have hMterm :
      |∑ i, M i * D i (D i φ) y| ≤ ∑ i, K * B2 i i := by
    calc
      |∑ i, M i * D i (D i φ) y| ≤ ∑ i, |M i * D i (D i φ) y| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, K * B2 i i := by
        apply Finset.sum_le_sum
        intro i hi
        rw [abs_mul]
        exact mul_le_mul (hM i) (hB2 i i |>.2 y) (abs_nonneg _) hK
  have hbaseTensor :
      |∑ i, ∑ j, tensor x i j * D i (D j φ) y| ≤
        ∑ i, ∑ j, (4 * B2r i j + 4 * B2 i j * r2 z) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    apply Finset.sum_le_sum
    intro i hi
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    apply Finset.sum_le_sum
    intro j hj
    rw [abs_mul]
    exact hsecond i j
  have hbaseDrift :
      |2 * ∑ i, x i * D i φ y| ≤
        2 * ∑ i, B1 i + 4 * ∑ i, B1r i + 4 * (∑ i, B1 i) * r2 z := by
    calc
      |2 * ∑ i, x i * D i φ y| = 2 * |∑ i, x i * D i φ y| := by
        rw [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
      _ ≤ 2 * ∑ i, |x i| * |D i φ y| := by
        have habs : |∑ i : Fin d, x i * D i φ y| ≤
            ∑ i, |x i * D i φ y| := by
          simpa using (Finset.abs_sum_le_sum_abs
            (fun i : Fin d => x i * D i φ y) Finset.univ)
        calc
          2 * |∑ i, x i * D i φ y| ≤ 2 * ∑ i, |x i * D i φ y| :=
            mul_le_mul_of_nonneg_left habs (by norm_num)
          _ = 2 * ∑ i, |x i| * |D i φ y| := by simp [abs_mul]
      _ ≤ 2 * ∑ i, (B1 i + 2 * B1r i + 2 * B1 i * r2 z) := by
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi => hfirst i) (by norm_num)
      _ = 2 * ∑ i, B1 i + 4 * ∑ i, B1r i + 4 * (∑ i, B1 i) * r2 z := by
        have hsum1 : ∑ i : Fin d, (2 * B1r i) = 2 * ∑ i, B1r i := by
          rw [Finset.mul_sum]
        have hsum2 : ∑ i : Fin d, (2 * B1 i * r2 z) =
            2 * (∑ i, B1 i) * r2 z := by
          calc
            ∑ i, (2 * B1 i * r2 z) = (∑ i, 2 * B1 i) * r2 z := by
              rw [← Finset.sum_mul]
            _ = (2 * ∑ i, B1 i) * r2 z := by rw [Finset.mul_sum]
            _ = 2 * (∑ i, B1 i) * r2 z := by ring
        calc
          2 * ∑ i, (B1 i + 2 * B1r i + 2 * B1 i * r2 z) =
              2 * (∑ i, B1 i + ∑ i, 2 * B1r i + ∑ i, 2 * B1 i * r2 z) := by
                congr 1
                simp only [Finset.sum_add_distrib]
          _ = 2 * (∑ i, B1 i + 2 * ∑ i, B1r i + 2 * (∑ i, B1 i) * r2 z) := by
                rw [hsum1, hsum2]
          _ = 2 * ∑ i, B1 i + 4 * ∑ i, B1r i + 4 * (∑ i, B1 i) * r2 z := by ring
  have hbase :
      |Landau.Velocity.backward 0 shifted x| ≤
        (∑ i, ∑ j, 4 * B2r i j) + 2 * (∑ i, B1 i) + 4 * (∑ i, B1r i) +
          ((∑ i, ∑ j, (4 * B2 i j)) + 4 * (∑ i, B1 i)) * r2 z := by
    change |Landau.Velocity.backward (fun _ : Fin d => 0) shifted x| ≤ _
    rw [backward_expansion (fun _ => 0) x hd hshift]
    simp only [add_zero, ite_self]
    simp_rw [hDD, hD]
    calc
      |(∑ i, ∑ j, tensor x i j * D i (D j φ) (x + r • z)) -
          2 * ∑ i, x i * D i φ (x + r • z)| ≤
          |∑ i, ∑ j, tensor x i j * D i (D j φ) (x + r • z)| +
            |2 * ∑ i, x i * D i φ (x + r • z)| := by
              have htriangle := abs_sub_le
                (∑ i, ∑ j, tensor x i j * D i (D j φ) (x + r • z)) (0:ℝ)
                (2 * ∑ i, x i * D i φ (x + r • z))
              simpa using htriangle
      _ ≤ _ := by
        have htensor := hbaseTensor
        have hdrift := hbaseDrift
        simp only [y] at htensor hdrift
        refine (add_le_add htensor hdrift).trans_eq ?_
        simp only [Finset.sum_add_distrib, ← Finset.sum_mul]
        ring
  have hMback :
      |Landau.Velocity.backward M shifted x| ≤ C0 + C1 * r2 z := by
    rw [backward_decompose M x shifted]
    simp_rw [hDD]
    calc
      |(∑ i, M i * D i (D i φ) y) + Landau.Velocity.backward 0 shifted x| ≤
          |∑ i, M i * D i (D i φ) y| + |Landau.Velocity.backward 0 shifted x| :=
        abs_add_le _ _
      _ ≤ (∑ i, K * B2 i i) +
          ((∑ i, ∑ j, 4 * B2r i j) + 2 * (∑ i, B1 i) + 4 * (∑ i, B1r i) +
            ((∑ i, ∑ j, 4 * B2 i j) + 4 * (∑ i, B1 i)) * r2 z) :=
        add_le_add hMterm hbase
      _ = C0 + C1 * r2 z := by dsimp [C0, C1]; ring
  calc
    |Landau.Velocity.backward M (fun u => φ (u + r • z)) x| =
        |Landau.Velocity.backward M shifted x| := by rfl
    _ ≤ C0 + C1 * r2 z := hMback
    _ ≤ (C0 + C1) * (1 + r2 z) := by
      have hz := r2_nonneg z
      nlinarith

#print axioms tag_backward_translate_bound

end
end Landau.Sharp
