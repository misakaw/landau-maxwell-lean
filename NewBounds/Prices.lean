module

public import Landau.HighVelocity

@[expose] public section

namespace Landau.High.Better
open Landau.Coordinate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000

/-! Control a single price directly by the total positive deviation.
The matrix entries have both an upper and a lower one-sided bound. -/

private theorem one_price {x y U n : ℝ} (hu : 0 ≤ U) (hu' : U < 1)
    (hx : 1-U ≤ x) (hy : y ≤ 1+U) (hxy : x ≤ y) (hn : y ≤ n) :
    price x y ≤ n * (U/(1-U)) := by
  have xp : 0 < x := by linarith
  have yp := xp.trans_le hxy
  have ht : (1+U)*(y-x) ≤ 2*U*y := by
    linarith only [mul_le_mul_of_nonneg_left hx (by linarith : 0 ≤ 1+U),
      mul_le_mul_of_nonneg_left hy (by linarith : 0 ≤ 1-U)]
  have hsq : (y-x)^2 ≤ U*y^2 := by
    have h1 : ((1+U)*(y-x))^2 ≤ (2*U*y)^2 :=
      pow_le_pow_left₀ (mul_nonneg (by linarith) (sub_nonneg.mpr hxy)) ht _
    apply (mul_le_mul_iff_right₀ (by positivity : 0 < (1+U)^2)).mp
    linarith only [h1,mul_nonneg (mul_nonneg hu (sq_nonneg y)) (sq_nonneg (1-U))]
  calc
    price x y = (y-x)^2/(x*y) := by rw [price,sub_sq_comm]
    _ ≤ U*y^2/(x*y) := div_le_div_of_nonneg_right hsq (by positivity)
    _ = y*(U/x) := by field_simp
    _ ≤ _ := mul_le_mul hn (div_le_div_of_nonneg_left hu (by linarith) hx)
      (by positivity) (yp.le.trans hn)

theorem price_tight {d : ℕ} (hd : 3 ≤ d) (M T : Fin d → ℝ)
    (hp : ∀ i, 0 < M i) (hm : ∑ i, M i = (d:ℝ))
    (ht : ∀ i, 0 < T i) (he : ∀ i, T i = (d:ℝ)-qDim d*M i)
    (i j : Fin d) : price (M i) (M j) ≤ (d:ℝ)/qDim d*(hotMass M/(1-hotMass M)) := by
  have hu := hotMass_nonneg M
  have hu' := hotMass_lt_one hd M T hp hm ht he
  have hx (a : Fin d) : 1-hotMass M ≤ M a := by
    by_cases h : M a < 1
    · have hmem : a ∈ hotSet M := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
      have hle : 1-M a ≤ hotMass M := Finset.single_le_sum (f := fun i => 1-M i)
        (fun i hi => sub_nonneg.mpr (Finset.mem_filter.mp hi).2.le) hmem
      linarith
    linarith
  have hy (a : Fin d) : M a ≤ 1+hotMass M := by
    by_cases h : M a < 1
    · linarith
    have hmem : a ∈ coldSet M := by simpa [hotSet,coldSet] using h
    have hle := Finset.single_le_sum (s := coldSet M) (f := fun i => M i-1)
      (fun i hi => by
        have hx' : ¬M i < 1 := by simpa [coldSet,hotSet] using hi
        linarith) hmem
    rw [cold_deviation_sum_eq_hotMass M hm] at hle
    linarith
  have hn (a : Fin d) : M a ≤ (d:ℝ)/qDim d :=
    (le_div_iff₀ (qDim_pos hd)).mpr (by linarith [ht a,he a])
  rcases le_total (M i) (M j) with h|h
  · exact one_price hu hu' (hx i) (hy j) h (hn j)
  rw [price_comm]
  exact one_price hu hu' (hx j) (hy i) h (hn i)

/-- The price row bound before the final quadratic majorization.
We retain the two branches of the maximum for the scalar optimization. -/
theorem rows_tight {d : ℕ} (hd : 3 ≤ d)
    (M T I : Fin d → ℝ) (hMpos : ∀ i, 0 < M i)
    (hMsum : (∑ i : Fin d, M i) = (d : ℝ))
    (hTpos : ∀ i, 0 < T i)
    (hTemp : ∀ i, T i = (d : ℝ) - qDim d * M i)
    (hFisher : ∀ i, 1 / T i ≤ I i)
    (hUpos : 0 < hotMass M) :
    highPairTotal M I ≤ (d : ℝ) * (hotMass M / (1 - hotMass M)) ^ 2 *
      (max 4 (Real.sqrt 2 * highW M I (hotMass M))) := by
  classical
  let U := hotMass M
  let rho := U / (1 - U)
  let X := highX M I U
  let Y := highY M I U
  let W := highW M I U
  let S := highAnisotropy M
  let D := (d : ℝ) * S
  let r := fun i j => highPair M i j
  let row := fun i => highPairRow M i
  let x := highCoordinateX M I
  have hUlt : U < 1 := by simpa [U] using hotMass_lt_one hd M T hMpos hMsum hTpos hTemp
  have hrho : 0 < rho := div_pos hUpos (by dsimp [U] at hUlt ⊢; linarith)
  have hbounds := hotcold_cancellation_bounds hd M T I hMpos hMsum hTpos hTemp hFisher hUpos
  have hXY : rho ^ 2 * (X ^ 2 + Y ^ 2) = xSquareSum x := by
    simpa [rho, X, Y, U] using hbounds.2.1
  have hWsq : W ^ 2 = X ^ 2 + Y ^ 2 := by
    dsimp [W]
    exact Real.sq_sqrt (add_nonneg (sq_nonneg X) (sq_nonneg Y))
  have hWpos : 0 ≤ W := by
    dsimp [W]
    exact Real.sqrt_nonneg _
  have hxsq : xSquareSum x = rho ^ 2 * W ^ 2 := by
    calc
      xSquareSum x = rho ^ 2 * (X ^ 2 + Y ^ 2) := hXY.symm
      _ = rho ^ 2 * W ^ 2 := by rw [hWsq]
  have hSpos : 0 ≤ S := by
    unfold S highAnisotropy
    exact Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (hMpos i).le
  have hSbound := anisotropy_hot_cold_bound M hMpos hMsum hUlt
  let y := 2 * U / (1 + U)
  have hy0 : 0 ≤ y := by dsimp [y]; positivity
  have hy1 : y ≤ 1 := by
    dsimp [y]
    apply (div_le_iff₀ (by linarith [hotMass_nonneg M])).2
    linarith [hUlt]
  have hrhoEq : rho = U / (1 - U) := rfl
  have hyEq : y = 2 * U / (1 + U) := rfl
  have hden1 : 1 - U ≠ 0 := ne_of_gt (by linarith)
  have hden2 : 1 + U ≠ 0 := ne_of_gt (by linarith [hUpos])
  have hsumEq : U ^ 2 / (1 - U) + U ^ 2 / (1 + U) = rho * y := by
    rw [hrhoEq, hyEq]
    field_simp [hden1, hden2]
    ring
  have hsumEq' : U ^ 2 / (1 - U) + U ^ 2 / (1 + U) =
      2 * rho ^ 2 * (1 - y) := by
    rw [hrhoEq, hyEq]
    field_simp [hden1, hden2]
    ring
  have hS1 : S ≤ rho * y := by simpa [S, U] using hSbound.trans_eq hsumEq
  have hS2 : S ≤ 2 * rho ^ 2 * (1 - y) := by simpa [S, U] using hSbound.trans_eq hsumEq'
  have htotal : (∑ i : Fin d, ∑ j : Fin d, r i j) = 2 * D := by
    calc
      (∑ i : Fin d, ∑ j : Fin d, r i j) =
          (2 * (d : ℝ)) * S := by
        simpa [r, S, highPair, highAnisotropy, Landau.Coordinate.imbalance] using
          (Landau.Coordinate.price_sum M hMsum hMpos)
      _ = 2 * D := by dsimp [D]; ring
  have hsymm : ∀ i j, r i j = r j i := by
    intro i j
    simp [r, highPair, Landau.Coordinate.price_comm]
  have hdiag : ∀ i, r i i = 0 := by
    intro i
    simp [r, highPair, Landau.Coordinate.price]
  have hrnonneg : ∀ i j, 0 ≤ r i j := by
    intro i j
    dsimp [r, highPair, Landau.Coordinate.price]
    exact div_nonneg (sq_nonneg _) (mul_pos (hMpos i) (hMpos j)).le
  have hrowSq : (∑ i : Fin d, (row i) ^ 2) ≤ 2 * D ^ 2 := by
    simpa [row, r, highPairRow, highPair] using
      (row_square_sum_bound r D hsymm hdiag hrnonneg htotal)
  have hrowSum : (∑ i : Fin d, row i) = 2 * D := by
    simpa [row, r, highPairRow, highPair] using htotal
  have hcross : (∑ i : Fin d, row i * x i) ≤
      Real.sqrt 2 * D * rho * W := by
    let c := ∑ i : Fin d, row i * x i
    let b := Real.sqrt 2 * D * rho * W
    have hCS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ row x
    have hCS' : c ^ 2 ≤ (∑ i : Fin d, row i ^ 2) * (∑ i : Fin d, x i ^ 2) := by
      simpa [c, xSquareSum] using hCS
    have hxnonneg : 0 ≤ xSquareSum x :=
      Finset.sum_nonneg fun i _ => sq_nonneg (x i)
    have hrows := mul_le_mul_of_nonneg_right hrowSq hxnonneg
    have hcSq : c ^ 2 ≤ 2 * D ^ 2 * (rho ^ 2 * W ^ 2) := by
      have hcSq' : c ^ 2 ≤ 2 * D ^ 2 * xSquareSum x := le_trans hCS' hrows
      rw [hxsq] at hcSq'
      exact hcSq'
    have hDpos : 0 ≤ D := mul_nonneg (by positivity) hSpos
    have hbpos : 0 ≤ b := by
      dsimp [b]
      positivity
    have hbSq : b ^ 2 = 2 * D ^ 2 * (rho ^ 2 * W ^ 2) := by
      dsimp [b]
      calc
        (Real.sqrt 2 * D * rho * W) ^ 2 =
            (Real.sqrt 2) ^ 2 * D ^ 2 * rho ^ 2 * W ^ 2 := by ring
        _ = 2 * D ^ 2 * (rho ^ 2 * W ^ 2) := by
          rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
          ring
    have hcbSq : c ^ 2 ≤ b ^ 2 := by rw [hbSq]; exact hcSq
    exact le_of_sq_le hbpos (by simpa [c, b] using hcbSq)
  have hPidentity : highPairTotal M I =
      (∑ i : Fin d, row i) + (∑ i : Fin d, row i * x i) := by
    change (∑ i : Fin d, (∑ j : Fin d, Landau.Coordinate.price (M i) (M j)) *
        (M i * I i)) = _
    calc
      ∑ i : Fin d, (∑ j : Fin d,
          Landau.Coordinate.price (M i) (M j)) * (M i * I i) =
          ∑ i : Fin d, (∑ j : Fin d,
          Landau.Coordinate.price (M i) (M j)) *
            (1 + (M i * I i - 1)) := by
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ = (∑ i : Fin d, row i) + (∑ i : Fin d, row i * x i) := by
        simp_rw [mul_add]
        rw [Finset.sum_add_distrib]
        simp only [mul_one]
        rfl
  have hPraw : highPairTotal M I ≤ 2 * D + Real.sqrt 2 * D * rho * W := by
    rw [hPidentity, hrowSum]
    linarith
  have hPairScalar : 4*(1-y)+Real.sqrt 2*y*W ≤ max 4 (Real.sqrt 2*W) := by
    have hl := mul_le_mul_of_nonneg_right (le_max_left (4:ℝ) (Real.sqrt 2*W))
      (sub_nonneg.mpr hy1)
    have hh := mul_le_mul_of_nonneg_right (le_max_right (4:ℝ) (Real.sqrt 2*W)) hy0
    linarith only [hl,hh]
  have hpairBound : highPairTotal M I ≤
      (d : ℝ) * rho ^ 2 * (max 4 (Real.sqrt 2 * W)) := by
    calc
      highPairTotal M I ≤ 2 * D + Real.sqrt 2 * D * rho * W := hPraw
      _ = (d : ℝ) * (2 * S + Real.sqrt 2 * S * rho * W) := by dsimp [D]; ring
      _ ≤ (d : ℝ) * (4 * rho ^ 2 * (1 - y) + Real.sqrt 2 * rho ^ 2 * y * W) := by
        have hfirst : 2 * S ≤ 4 * rho ^ 2 * (1 - y) := by linarith [hS2]
        have hsecond : Real.sqrt 2 * S * rho * W ≤
            Real.sqrt 2 * rho ^ 2 * y * W := by
          have hp := mul_le_mul_of_nonneg_right hS1
            (mul_nonneg (Real.sqrt_nonneg (2 : ℝ))
              (mul_nonneg hrho.le hWpos))
          nlinarith [hp]
        exact mul_le_mul_of_nonneg_left (add_le_add hfirst hsecond) (by positivity)
      _ = (d : ℝ) * rho ^ 2 * (4 * (1 - y) + Real.sqrt 2 * y * W) := by ring
      _ ≤ (d : ℝ) * rho ^ 2 * (max 4 (Real.sqrt 2 * W)) := by
        exact mul_le_mul_of_nonneg_left hPairScalar (by positivity)
  simpa [rho, U, W] using hpairBound


end
end Landau.High.Better
