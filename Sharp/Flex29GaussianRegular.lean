module
public import Sharp.Flex29GaussianBounds
public import Sharp.Flex29Posterior
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Filter Topology
open scoped Matrix ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Flex
variable {d : ℕ}

theorem HasPolynomialGrowthD.raise {f : Space d → ℝ} {k l : ℕ}
    (hkl : k ≤ l) (hf : HasPolynomialGrowthD f k) : HasPolynomialGrowthD f l := by
  rcases hf with ⟨C, hC, hb⟩
  refine ⟨C, hC, fun X => ?_⟩
  have hbase : 1 ≤ 1 + r2 X := by have h := r2_nonneg X; linarith
  have hpow : (1+r2 X)^k ≤ (1+r2 X)^l := by
    calc
      (1+r2 X)^k = (1+r2 X)^k * 1 := by ring
      _ ≤ (1+r2 X)^k * (1+r2 X)^(l-k) :=
        mul_le_mul_of_nonneg_left (one_le_pow₀ hbase) (pow_nonneg (by positivity) _)
      _ = (1+r2 X)^l := by rw [← pow_add]; congr 1; omega
  exact (hb X).trans (mul_le_mul_of_nonneg_left hpow hC)

private theorem coordinate_growthD (j : Fin d) :
    HasPolynomialGrowthD (fun X : Space d => X j) 1 := by
  refine ⟨1, by norm_num, fun X => ?_⟩
  rw [Real.norm_eq_abs]
  have hcoord : (X j)^2 ≤ r2 X := by
    unfold r2
    exact Finset.single_le_sum (fun i hi => sq_nonneg (X i)) (Finset.mem_univ j)
  have habs : |X j| ≤ 1+(X j)^2 := by
    nlinarith [sq_nonneg (|X j|-(1/2:ℝ)), sq_abs (X j)]
  nlinarith

private theorem gaussian_score_component_growthD (P : Mat d) (Y : Space d)
    (j : Fin d) : HasPolynomialGrowthD (fun X => Flex.score P Y X j) 1 := by
  have hsum : (fun X : Space d => Flex.score P Y X j) =
      fun X => ∑ k : Fin d, P⁻¹ j k * (X k-Y k) := by
    funext X
    simp [Flex.score, Matrix.mulVec, dotProduct]
  rw [hsum]
  apply HasPolynomialGrowthD.sum
  intro k
  exact (coordinate_growthD k).add (HasPolynomialGrowthD.constant (Y k) 1).neg |>.const_mul (P⁻¹ j k)

private theorem gaussian_score_smoothD (P : Mat d) (Y : Space d) (j : Fin d) :
    ContDiff ℝ ∞ (fun X : Space d => Flex.score P Y X j) := by
  rw [show (fun X : Space d => Flex.score P Y X j) =
      fun X => ∑ k : Fin d, P⁻¹ j k * (X k-Y k) by
        funext X
        simp [Flex.score, Matrix.mulVec, dotProduct]]
  exact ContDiff.sum fun k _ => contDiff_const.mul
    ((contDiff_apply ℝ (fun _ : Fin d => ℝ) k).sub contDiff_const)

private theorem gaussian_speed_smoothD (P : Mat d) (Y m : Space d)
    (B : Mat d) : ContDiff ℝ ∞ (Flex.scoreQuadratic P Y m B) := by
  let S : Space d → Space d := fun X => Flex.score P Y X
  let BS : Space d → Space d := fun X => B *ᵥ S X
  have hs (j : Fin d) : ContDiff ℝ ∞ (fun X : Space d => S X j) :=
    gaussian_score_smoothD P Y j
  have hbs (j : Fin d) : ContDiff ℝ ∞ (fun X : Space d => BS X j) := by
    rw [show (fun X : Space d => BS X j) =
        fun X => ∑ k : Fin d, B j k * S X k by
          funext X
          simp [BS, Matrix.mulVec, dotProduct]]
    exact ContDiff.sum fun k _ => contDiff_const.mul (hs k)
  rw [show Flex.scoreQuadratic P Y m B = fun X =>
      vdot (S X) m + (vdot (S X) (B *ᵥ S X)-Matrix.trace (P⁻¹*B))/2 by rfl]
  have hlin : ContDiff ℝ ∞ (fun X : Space d => vdot (S X) m) :=
    ContDiff.sum fun j _ => (hs j).mul contDiff_const
  have hquad : ContDiff ℝ ∞ (fun X : Space d => vdot (S X) (B *ᵥ S X)) :=
    ContDiff.sum fun j _ => (hs j).mul (hbs j)
  exact hlin.add ((hquad.sub contDiff_const).div_const 2)

private theorem gaussian_score_component_hasGrowthD (P : Mat d) (Y : Space d)
    (j : Fin d) : HasPolynomialGrowthD (fun X => Flex.score P Y X j) 1 :=
  gaussian_score_component_growthD P Y j

private theorem gaussian_speed_growthD {P B : Mat d} (Y m : Space d) :
    HasPolynomialGrowthD (Flex.scoreQuadratic P Y m B) 2 := by
  let S : Space d → Space d := fun X => Flex.score P Y X
  let BS : Space d → Space d := fun X => B *ᵥ S X
  have hs (j : Fin d) : HasPolynomialGrowthD (fun X => S X j) 1 :=
    gaussian_score_component_growthD P Y j
  have hbs (j : Fin d) : HasPolynomialGrowthD (fun X => BS X j) 1 := by
    have heq : (fun X : Space d => BS X j) =
        fun X => ∑ k : Fin d, B j k * S X k := by
      funext X
      simp [BS, Matrix.mulVec, dotProduct]
    rw [heq]
    apply HasPolynomialGrowthD.sum
    intro k
    exact (hs k).const_mul (B j k)
  have hlin : HasPolynomialGrowthD (fun X => vdot (S X) m) 1 := by
    have hd : HasPolynomialGrowthD (fun X => dotD m (S X)) 1 :=
      HasPolynomialGrowthD.dot (u := m) (fun j => hs j)
    have heq : (fun X : Space d => vdot (S X) m) = fun X => dotD m (S X) := by
      funext X
      dsimp [vdot, dotD]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    rw [heq]
    exact hd
  have hquad : HasPolynomialGrowthD (fun X => vdot (S X) (B *ᵥ S X)) 2 := by
    rw [show (fun X : Space d => vdot (S X) (B *ᵥ S X)) =
        fun X => ∑ j : Fin d, S X j * BS X j by
          funext X
          simp [BS, vdot]]
    apply HasPolynomialGrowthD.sum
    intro j
    exact (hs j).mul (hbs j)
  have htrace : HasPolynomialGrowthD (fun _ : Space d => Matrix.trace (P⁻¹*B)) 2 :=
    HasPolynomialGrowthD.constant _ _
  have hquad' : HasPolynomialGrowthD
      (fun X => (vdot (S X) (B *ᵥ S X)-Matrix.trace (P⁻¹*B))/2) 2 := by
    have hh := (hquad.add htrace.neg).const_mul (1/2)
    have heq : (fun X : Space d =>
        (vdot (S X) (B *ᵥ S X)-Matrix.trace (P⁻¹*B))/2) =
        fun X => (1/2 : ℝ) *
          (vdot (S X) (B *ᵥ S X)-Matrix.trace (P⁻¹*B)) := by
      funext X
      ring
    rw [heq]
    exact hh
  have hspeed : HasPolynomialGrowthD
      (fun X => vdot (S X) m +
        (vdot (S X) (B *ᵥ S X)-Matrix.trace (P⁻¹*B))/2) 2 := by
    exact (hlin.raise (by norm_num)).add hquad'
  change HasPolynomialGrowthD (fun X => vdot (S X) m +
    (vdot (S X) (B *ᵥ S X)-Matrix.trace (P⁻¹*B))/2) 2
  exact hspeed

private theorem gaussian_speed_derivative_growthD {P B : Mat d}
    (hP : P.PosDef) (hB : B.IsSymm) (Y m : Space d) (j : Fin d) :
    HasPolynomialGrowthD
      (fun X => D j (fun Z => Flex.scoreQuadratic P Y m B Z) X) 3 := by
  have hs (k : Fin d) : HasPolynomialGrowthD (fun X => Flex.score P Y X k) 1 :=
    gaussian_score_component_growthD P Y k
  have hBS (k : Fin d) : HasPolynomialGrowthD
      (fun X => ((P⁻¹ * B) *ᵥ Flex.score P Y X) k) 1 := by
    have heq : (fun X : Space d => ((P⁻¹ * B) *ᵥ Flex.score P Y X) k) =
        fun X => ∑ l : Fin d, (P⁻¹*B) k l * Flex.score P Y X l := by
      funext X
      simp [Matrix.mulVec, dotProduct]
    rw [heq]
    apply HasPolynomialGrowthD.sum
    intro l
    exact (hs l).const_mul ((P⁻¹*B) k l)
  have hconst : HasPolynomialGrowthD (fun _ : Space d => (P⁻¹ *ᵥ m) j) 1 :=
    HasPolynomialGrowthD.constant _ _
  have hsum : HasPolynomialGrowthD
      (fun X => (P⁻¹ *ᵥ m) j + ((P⁻¹ * B) *ᵥ Flex.score P Y X) j) 1 :=
    hconst.add (hBS j)
  have hD := gaussianScoreQuadratic_D hP hB Y m
  have heq : (fun X : Space d => D j (fun Z => Flex.scoreQuadratic P Y m B Z) X) =
      fun X => (P⁻¹ *ᵥ m) j + ((P⁻¹ * B) *ᵥ Flex.score P Y X) j := by
    funext X
    rw [hD X j]
    rw [Matrix.mulVec_mulVec]
    rfl
  rw [heq]
  exact hsum.raise (by norm_num)

theorem gaussianFamily_regularD {n : ℕ} (w : Fin n → ℝ)
    (P : Fin n → (Mat d)) (Y m : Fin n → Space d)
    (B : Fin n → (Mat d))
    (hw : ∀ i, 0 ≤ w i) (hwSum : ∑ i, w i = 1)
    (hP : ∀ i, (P i).PosDef) (hB : ∀ i, (B i).IsSymm) :
    Regular w (fun i X => Flex.normal (P i) (Y i) X)
      (fun i X => Flex.score (P i) (Y i) X)
      (fun i X => Flex.scoreQuadratic (P i) (Y i) (m i) (B i) X) := by
  have hden := Flex.gaussian_mixture_density_pos P Y w hP hw hwSum
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro X
    refine ⟨?_, hden X⟩
    intro i
    exact mul_nonneg (hw i) (Flex.normal_pos (hP i) (Y i) X).le
  · intro i
    exact Flex.normal_smooth (P i) (Y i)
  · intro i
    exact gaussian_normal_hasEnvelopeD (hP i) (Y i)
  · intro i j
    exact gaussian_score_smoothD (P i) (Y i) j
  · intro i j
    exact gaussian_score_component_growthD (P i) (Y i) j
  · intro i
    exact gaussian_speed_smoothD (P i) (Y i) (m i) (B i)
  · intro i
    exact gaussian_speed_growthD (Y i) (m i)
  · intro i j X
    -- The coordinate partial and the Fréchet coordinate derivative agree for smooth functions.
    have hsm := Flex.normal_smooth (P i) (Y i)
    have hline := contDiff_coordinateGradientD hsm X j
    have hupd (s : ℝ) : Function.update X j (s+X j) = X+s • e j := by
      ext k
      by_cases hkj : k=j
      · subst k
        simp [e]
        ring
      · have hjk : j≠k := Ne.symm hkj
        simp [hkj,hjk,e]
    have hshift : HasDerivAt (fun s : ℝ => s+X j) 1 0 := by
      simpa using (hasDerivAt_id 0).add_const (X j)
    have hline' : HasDerivAt
        (fun y => Flex.normal (P i) (Y i) (Function.update X j y))
        (D j (fun X => Flex.normal (P i) (Y i) X) X) (0+X j) := by
      simpa using hline
    have hcomp := hline'.comp 0 hshift
    have hfun : (fun s => Flex.normal (P i) (Y i) (Function.update X j (s+X j))) =
        fun s => Flex.normal (P i) (Y i) (X+s • e j) := by
      funext s
      rw [hupd]
    have hcoord : Flex.Dcoord (Flex.normal (P i) (Y i)) j X =
        D j (fun Z => Flex.normal (P i) (Y i) Z) X := by
      unfold Flex.Dcoord
      rw [show (fun s : ℝ => Flex.normal (P i) (Y i) (X+s • e j)) =
          fun s => Flex.normal (P i) (Y i) (Function.update X j (s+X j)) by
            funext s
            rw [hupd]]
      simpa [Function.comp_def] using hcomp.deriv
    calc
      D j (fun Z => Flex.normal (P i) (Y i) Z) X =
          Flex.Dcoord (Flex.normal (P i) (Y i)) j X := hcoord.symm
      _ =
          -Flex.score (P i) (Y i) X j * Flex.normal (P i) (Y i) X :=
        Flex.normal_partial (hP i) (Y i) X j
      _ = -(Flex.normal (P i) (Y i) X * Flex.score (P i) (Y i) X j) := by ring
  · intro i j
    exact gaussian_speed_derivative_growthD (hP i) (hB i) (Y i) (m i) j

end Flex
end
end Landau.Sharp
