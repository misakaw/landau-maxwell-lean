module
public import Sharp.TriBayes28GaussianBounds
public import Sharp.TriGauss28Posterior
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Filter Topology
open scoped Matrix ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace TriBayes

theorem HasPolynomialGrowth3.raise {f : Point3 → ℝ} {k l : ℕ}
    (hkl : k ≤ l) (hf : HasPolynomialGrowth3 f k) : HasPolynomialGrowth3 f l := by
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

private theorem coordinate_growth3 (j : Fin 3) :
    HasPolynomialGrowth3 (fun X : Point3 => X j) 1 := by
  refine ⟨1, by norm_num, fun X => ?_⟩
  rw [Real.norm_eq_abs]
  have hcoord : (X j)^2 ≤ r2 X := by
    unfold r2
    exact Finset.single_le_sum (fun i hi => sq_nonneg (X i)) (Finset.mem_univ j)
  have habs : |X j| ≤ 1+(X j)^2 := by
    nlinarith [sq_nonneg (|X j|-(1/2:ℝ)), sq_abs (X j)]
  nlinarith

private theorem gaussian_score_component_growth3 (P : TriGauss.Mat) (Y : Point3)
    (j : Fin 3) : HasPolynomialGrowth3 (fun X => TriGauss.score P Y X j) 1 := by
  have hsum : (fun X : Point3 => TriGauss.score P Y X j) =
      fun X => ∑ k : Fin 3, P⁻¹ j k * (X k-Y k) := by
    funext X
    simp [TriGauss.score, Matrix.mulVec, dotProduct]
  rw [hsum]
  apply HasPolynomialGrowth3.sum
  intro k
  exact (coordinate_growth3 k).add (HasPolynomialGrowth3.constant (Y k) 1).neg |>.const_mul (P⁻¹ j k)

private theorem gaussian_score_smooth3 (P : TriGauss.Mat) (Y : Point3) (j : Fin 3) :
    ContDiff ℝ ∞ (fun X : Point3 => TriGauss.score P Y X j) := by
  rw [show (fun X : Point3 => TriGauss.score P Y X j) =
      fun X => ∑ k : Fin 3, P⁻¹ j k * (X k-Y k) by
        funext X
        simp [TriGauss.score, Matrix.mulVec, dotProduct]]
  exact ContDiff.sum fun k _ => contDiff_const.mul
    ((contDiff_apply ℝ (fun _ : Fin 3 => ℝ) k).sub contDiff_const)

private theorem gaussian_speed_smooth3 (P : TriGauss.Mat) (Y m : Point3)
    (B : TriGauss.Mat) : ContDiff ℝ ∞ (TriGauss.scoreQuadratic P Y m B) := by
  let S : Point3 → Point3 := fun X => TriGauss.score P Y X
  let BS : Point3 → Point3 := fun X => B *ᵥ S X
  have hs (j : Fin 3) : ContDiff ℝ ∞ (fun X : Point3 => S X j) :=
    gaussian_score_smooth3 P Y j
  have hbs (j : Fin 3) : ContDiff ℝ ∞ (fun X : Point3 => BS X j) := by
    rw [show (fun X : Point3 => BS X j) =
        fun X => ∑ k : Fin 3, B j k * S X k by
          funext X
          simp [BS, Matrix.mulVec, dotProduct]]
    exact ContDiff.sum fun k _ => contDiff_const.mul (hs k)
  rw [show TriGauss.scoreQuadratic P Y m B = fun X =>
      vdot (S X) m + (vdot (S X) (B *ᵥ S X)-Matrix.trace (P⁻¹*B))/2 by rfl]
  have hlin : ContDiff ℝ ∞ (fun X : Point3 => vdot (S X) m) :=
    ContDiff.sum fun j _ => (hs j).mul contDiff_const
  have hquad : ContDiff ℝ ∞ (fun X : Point3 => vdot (S X) (B *ᵥ S X)) :=
    ContDiff.sum fun j _ => (hs j).mul (hbs j)
  exact hlin.add ((hquad.sub contDiff_const).div_const 2)

private theorem gaussian_score_component_hasGrowth3 (P : TriGauss.Mat) (Y : Point3)
    (j : Fin 3) : HasPolynomialGrowth3 (fun X => TriGauss.score P Y X j) 1 :=
  gaussian_score_component_growth3 P Y j

private theorem gaussian_speed_growth3 {P B : TriGauss.Mat} (Y m : Point3) :
    HasPolynomialGrowth3 (TriGauss.scoreQuadratic P Y m B) 2 := by
  let S : Point3 → Point3 := fun X => TriGauss.score P Y X
  let BS : Point3 → Point3 := fun X => B *ᵥ S X
  have hs (j : Fin 3) : HasPolynomialGrowth3 (fun X => S X j) 1 :=
    gaussian_score_component_growth3 P Y j
  have hbs (j : Fin 3) : HasPolynomialGrowth3 (fun X => BS X j) 1 := by
    have heq : (fun X : Point3 => BS X j) =
        fun X => ∑ k : Fin 3, B j k * S X k := by
      funext X
      simp [BS, Matrix.mulVec, dotProduct]
    rw [heq]
    apply HasPolynomialGrowth3.sum
    intro k
    exact (hs k).const_mul (B j k)
  have hlin : HasPolynomialGrowth3 (fun X => vdot (S X) m) 1 := by
    have hd : HasPolynomialGrowth3 (fun X => dot3 m (S X)) 1 :=
      HasPolynomialGrowth3.dot (u := m) (fun j => hs j)
    have heq : (fun X : Point3 => vdot (S X) m) = fun X => dot3 m (S X) := by
      funext X
      dsimp [vdot, dot3]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    rw [heq]
    exact hd
  have hquad : HasPolynomialGrowth3 (fun X => vdot (S X) (B *ᵥ S X)) 2 := by
    rw [show (fun X : Point3 => vdot (S X) (B *ᵥ S X)) =
        fun X => ∑ j : Fin 3, S X j * BS X j by
          funext X
          simp [BS, vdot]]
    apply HasPolynomialGrowth3.sum
    intro j
    exact (hs j).mul (hbs j)
  have htrace : HasPolynomialGrowth3 (fun _ : Point3 => Matrix.trace (P⁻¹*B)) 2 :=
    HasPolynomialGrowth3.constant _ _
  have hquad' : HasPolynomialGrowth3
      (fun X => (vdot (S X) (B *ᵥ S X)-Matrix.trace (P⁻¹*B))/2) 2 := by
    have hh := (hquad.add htrace.neg).const_mul (1/2)
    have heq : (fun X : Point3 =>
        (vdot (S X) (B *ᵥ S X)-Matrix.trace (P⁻¹*B))/2) =
        fun X => (1/2 : ℝ) *
          (vdot (S X) (B *ᵥ S X)-Matrix.trace (P⁻¹*B)) := by
      funext X
      ring
    rw [heq]
    exact hh
  have hspeed : HasPolynomialGrowth3
      (fun X => vdot (S X) m +
        (vdot (S X) (B *ᵥ S X)-Matrix.trace (P⁻¹*B))/2) 2 := by
    exact (hlin.raise (by norm_num)).add hquad'
  change HasPolynomialGrowth3 (fun X => vdot (S X) m +
    (vdot (S X) (B *ᵥ S X)-Matrix.trace (P⁻¹*B))/2) 2
  exact hspeed

private theorem gaussian_speed_derivative_growth3 {P B : TriGauss.Mat}
    (hP : P.PosDef) (hB : B.IsSymm) (Y m : Point3) (j : Fin 3) :
    HasPolynomialGrowth3
      (fun X => D j (fun Z => TriGauss.scoreQuadratic P Y m B Z) X) 3 := by
  have hs (k : Fin 3) : HasPolynomialGrowth3 (fun X => TriGauss.score P Y X k) 1 :=
    gaussian_score_component_growth3 P Y k
  have hBS (k : Fin 3) : HasPolynomialGrowth3
      (fun X => ((P⁻¹ * B) *ᵥ TriGauss.score P Y X) k) 1 := by
    have heq : (fun X : Point3 => ((P⁻¹ * B) *ᵥ TriGauss.score P Y X) k) =
        fun X => ∑ l : Fin 3, (P⁻¹*B) k l * TriGauss.score P Y X l := by
      funext X
      simp [Matrix.mulVec, dotProduct]
    rw [heq]
    apply HasPolynomialGrowth3.sum
    intro l
    exact (hs l).const_mul ((P⁻¹*B) k l)
  have hconst : HasPolynomialGrowth3 (fun _ : Point3 => (P⁻¹ *ᵥ m) j) 1 :=
    HasPolynomialGrowth3.constant _ _
  have hsum : HasPolynomialGrowth3
      (fun X => (P⁻¹ *ᵥ m) j + ((P⁻¹ * B) *ᵥ TriGauss.score P Y X) j) 1 :=
    hconst.add (hBS j)
  have hD := gaussianScoreQuadratic_D hP hB Y m
  have heq : (fun X : Point3 => D j (fun Z => TriGauss.scoreQuadratic P Y m B Z) X) =
      fun X => (P⁻¹ *ᵥ m) j + ((P⁻¹ * B) *ᵥ TriGauss.score P Y X) j := by
    funext X
    rw [hD X j]
    rw [Matrix.mulVec_mulVec]
    rfl
  rw [heq]
  exact hsum.raise (by norm_num)

theorem gaussianFamily_regular3 {n : ℕ} (w : Fin n → ℝ)
    (P : Fin n → TriGauss.Mat) (Y m : Fin n → Point3)
    (B : Fin n → TriGauss.Mat)
    (hw : ∀ i, 0 ≤ w i) (hwSum : ∑ i, w i = 1)
    (hP : ∀ i, (P i).PosDef) (hB : ∀ i, (B i).IsSymm) :
    Regular w (fun i X => TriGauss.normal (P i) (Y i) X)
      (fun i X => TriGauss.score (P i) (Y i) X)
      (fun i X => TriGauss.scoreQuadratic (P i) (Y i) (m i) (B i) X) := by
  have hden := TriGauss.gaussian_mixture_density_pos P Y w hP hw hwSum
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro X
    refine ⟨?_, hden X⟩
    intro i
    exact mul_nonneg (hw i) (TriGauss.normal_pos (hP i) (Y i) X).le
  · intro i
    exact TriGauss.normal_smooth (P i) (Y i)
  · intro i
    exact gaussian_normal_hasEnvelope3 (hP i) (Y i)
  · intro i j
    exact gaussian_score_smooth3 (P i) (Y i) j
  · intro i j
    exact gaussian_score_component_growth3 (P i) (Y i) j
  · intro i
    exact gaussian_speed_smooth3 (P i) (Y i) (m i) (B i)
  · intro i
    exact gaussian_speed_growth3 (Y i) (m i)
  · intro i j X
    -- The coordinate partial and the Fréchet coordinate derivative agree for smooth functions.
    have hsm := TriGauss.normal_smooth (P i) (Y i)
    have hline := contDiff_coordinateGradient3 hsm X j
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
        (fun y => TriGauss.normal (P i) (Y i) (Function.update X j y))
        (D j (fun X => TriGauss.normal (P i) (Y i) X) X) (0+X j) := by
      simpa using hline
    have hcomp := hline'.comp 0 hshift
    have hfun : (fun s => TriGauss.normal (P i) (Y i) (Function.update X j (s+X j))) =
        fun s => TriGauss.normal (P i) (Y i) (X+s • e j) := by
      funext s
      rw [hupd]
    have hcoord : TriGauss.Dcoord (TriGauss.normal (P i) (Y i)) j X =
        D j (fun Z => TriGauss.normal (P i) (Y i) Z) X := by
      unfold TriGauss.Dcoord
      rw [show (fun s : ℝ => TriGauss.normal (P i) (Y i) (X+s • e j)) =
          fun s => TriGauss.normal (P i) (Y i) (Function.update X j (s+X j)) by
            funext s
            rw [hupd]]
      simpa [Function.comp_def] using hcomp.deriv
    calc
      D j (fun Z => TriGauss.normal (P i) (Y i) Z) X =
          TriGauss.Dcoord (TriGauss.normal (P i) (Y i)) j X := hcoord.symm
      _ =
          -TriGauss.score (P i) (Y i) X j * TriGauss.normal (P i) (Y i) X :=
        TriGauss.normal_partial (hP i) (Y i) X j
      _ = -(TriGauss.normal (P i) (Y i) X * TriGauss.score (P i) (Y i) X j) := by ring
  · intro i j
    exact gaussian_speed_derivative_growth3 (hP i) (hB i) (Y i) (m i) j

end TriBayes
end
end Landau.Sharp
