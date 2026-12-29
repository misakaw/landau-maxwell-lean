module
public import Sharp.Flex29UniformAction
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Filter Topology Set
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Flex
variable {d : ℕ}

private theorem posterior_uniform_abs_boundD {n : ℕ} {w : Fin n → ℝ}
    {R : Fin n → Space d → ℝ} {f : Fin n → Space d → ℝ}
    {X : Space d} {C : ℝ} {k : ℕ} (hpos : TiltMixed.Positive w R X)
    (hf : ∀ i, |f i X| ≤ C*(1+r2 X)^k) :
    |AngleMix.posterior w R f X| ≤ C*(1+r2 X)^k := by
  rw [AngleMix.posterior_eq_sum_weights]
  calc
    |∑ i, AngleMix.posteriorWeight w R i X * f i X| ≤
        ∑ i, |AngleMix.posteriorWeight w R i X * f i X| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, AngleMix.posteriorWeight w R i X * (C*(1+r2 X)^k) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [abs_mul, abs_of_nonneg (hpos.weights i)]
      have hb : 0 ≤ (1+r2 X)^k := by
        have hx := r2_nonneg X
        positivity
      exact mul_le_mul_of_nonneg_left (hf i) (hpos.weights i)
    _ = C*(1+r2 X)^k := by
      rw [← Finset.sum_mul, AngleMix.posteriorWeight_sum w R X hpos.pos.ne']
      ring

/-- Uniform coefficient bounds for Gaussian scores and speeds imply the three
polynomial bounds needed by the action differentiation theorem. The only
mixture input is positivity of the finite Bayes law on the compact parameter
interval. -/
theorem actionPolynomialBounds3_of_componentBounds
    {n : ℕ} (w : Fin n → ℝ)
    (R : ℝ → Fin n → Space d → ℝ) (V Vdot : ℝ → Fin n → Space d)
    (S : ℝ → Fin n → Space d → Space d) (T : ℝ → Fin n → Space d → ℝ)
    (K : Set ℝ) (CS CT CD CV CVD : ℝ)
    (hreg : ∀ q ∈ K, Regular w (R q) (S q) (T q))
    (hCS : 0 ≤ CS) (hCT : 0 ≤ CT) (hCD : 0 ≤ CD)
    (hCV : 0 ≤ CV) (hCVD : 0 ≤ CVD)
    (hS : ∀ q ∈ K, ∀ i j X, |S q i X j| ≤ CS*(1+r2 X))
    (hT : ∀ q ∈ K, ∀ i X, |T q i X| ≤ CT*(1+r2 X)^2)
    (hDT : ∀ q ∈ K, ∀ i j X, |D j (T q i) X| ≤ CD*(1+r2 X))
    (hV : ∀ q ∈ K, ∀ i j, |V q i j| ≤ CV)
    (hVDot : ∀ q ∈ K, ∀ i j, |Vdot q i j| ≤ CVD) :
    UniformPolynomialBoundD K
      (fun q i X => dotD (Vdot q i) (observedNegativeScoreD w (R q) (S q) X)) 3 ∧
    UniformPolynomialBoundD K
      (fun q i X => T q i X * dotD (V q i) (observedNegativeScoreD w (R q) (S q) X)) 3 ∧
    UniformPolynomialBoundD K
      (fun q i X => dotD (V q i)
        (gradD (AngleMix.posterior w (R q) (T q)) X)) 3 := by
  have hb (X : Space d) : 1 ≤ 1+r2 X := by
    have hx := r2_nonneg X
    linarith
  have hp (q : ℝ) (hq : q ∈ K) (X : Space d) :
      ∀ j, |observedNegativeScoreD w (R q) (S q) X j| ≤ CS*(1+r2 X) := by
    intro j
    rw [observedNegativeScoreD]
    rw [abs_neg]
    have hp' := posterior_uniform_abs_boundD (w := w) (R := R q)
      (f := fun i Z => S q i Z j) (X := X) (C := CS) (k := 1)
      ((hreg q hq).pos X) (fun i => by
        simpa using hS q hq i j X)
    simpa [pow_one] using hp'
  let Cgrad : ℝ := CD + 2*CS*CT
  have hCgrad : 0 ≤ Cgrad := by dsimp [Cgrad]; positivity
  have hgrad (q : ℝ) (hq : q ∈ K) (X : Space d) (j : Fin d) :
      |D j (AngleMix.posterior w (R q) (T q)) X| ≤ Cgrad*(1+r2 X)^3 := by
    have hregq := hreg q hq
    have hformula := Bayes.post_gradient hregq.pos hregq.smooth
      hregq.speedSmooth hregq.gradient j X
    rw [hformula]
    have h0 := posterior_uniform_abs_boundD (w := w) (R := R q)
      (f := fun i Z => D j (T q i) Z) (X := X) (C := CD) (k := 1)
      (hregq.pos X) (fun i => by simpa using hDT q hq i j X)
    have h1 := posterior_uniform_abs_boundD (w := w) (R := R q)
      (f := fun i Z => -S q i Z j*T q i Z) (X := X) (C := CS*CT) (k := 3)
      (hregq.pos X) (fun i => by
        rw [abs_mul, abs_neg]
        calc
          abs (S q i X j)*abs (T q i X) ≤ (CS*(1+r2 X))*abs (T q i X) :=
            mul_le_mul_of_nonneg_right (hS q hq i j X) (abs_nonneg _)
          _ ≤ (CS*(1+r2 X))*(CT*(1+r2 X)^2) :=
            mul_le_mul_of_nonneg_left (hT q hq i X)
              (mul_nonneg hCS (by have := r2_nonneg X; positivity))
          _ = CS*CT*(1+r2 X)^3 := by ring)
    have h2 := posterior_uniform_abs_boundD (w := w) (R := R q)
      (f := fun i Z => S q i Z j) (X := X) (C := CS) (k := 1)
      (hregq.pos X) (fun i => by simpa using hS q hq i j X)
    have h3 := posterior_uniform_abs_boundD (w := w) (R := R q)
      (f := fun i Z => T q i Z) (X := X) (C := CT) (k := 2)
      (hregq.pos X) (fun i => hT q hq i X)
    have hnegPost : AngleMix.posterior w (R q) (fun i Z => -S q i Z j) X =
        -AngleMix.posterior w (R q) (fun i Z => S q i Z j) X := by
      unfold AngleMix.posterior
      rw [AngleMix.numerator_neg]
      ring
    have hmul : |AngleMix.posterior w (R q) (fun i Z => -S q i Z j) X *
        AngleMix.posterior w (R q) (T q) X| ≤ CS*CT*(1+r2 X)^3 := by
      rw [abs_mul, hnegPost, abs_neg]
      calc
        _ ≤ (CS*(1+r2 X))*(CT*(1+r2 X)^2) := by
          have h2' : |AngleMix.posterior w (R q) (fun i Z => S q i Z j) X| ≤
              CS*(1+r2 X) := by simpa [pow_one] using h2
          have hleft : 0 ≤ CS*(1+r2 X) :=
            mul_nonneg hCS (by have := r2_nonneg X; linarith)
          exact mul_le_mul h2' h3 (abs_nonneg _) hleft
        _ = CS*CT*(1+r2 X)^3 := by ring
    have hbase2 : (1+r2 X)^2 ≤ (1+r2 X)^3 := by
      have hnonneg : 0 ≤ 1+r2 X := by have := r2_nonneg X; linarith
      calc
        (1+r2 X)^2 = (1+r2 X)^2 * 1 := by ring
        _ ≤ (1+r2 X)^2 * (1+r2 X) :=
          mul_le_mul_of_nonneg_left (hb X) (sq_nonneg _)
        _ = (1+r2 X)^3 := by ring
    have hbase1 : 1+r2 X ≤ (1+r2 X)^3 := by
      calc
        1+r2 X ≤ (1+r2 X)^2 := by nlinarith [hb X]
        _ ≤ (1+r2 X)^3 := hbase2
    have h0' : |AngleMix.posterior w (R q) (fun i Z => D j (T q i) Z) X| ≤
        CD*(1+r2 X)^3 := by
      have h0' : |AngleMix.posterior w (R q) (fun i Z => D j (T q i) Z) X| ≤
          CD*(1+r2 X) := by simpa [pow_one] using h0
      exact h0'.trans (mul_le_mul_of_nonneg_left hbase1 hCD)
    have h1' : |AngleMix.posterior w (R q) (fun i Z => -S q i Z j*T q i Z) X| ≤
        CS*CT*(1+r2 X)^3 := h1
    have hsum := abs_add_le
      (AngleMix.posterior w (R q) (fun i Z => D j (T q i) Z) X)
      (AngleMix.posterior w (R q) (fun i Z => -S q i Z j*T q i Z) X)
    have hfinal : |(AngleMix.posterior w (R q)
        (fun i Z => D j (T q i) Z) X +
        AngleMix.posterior w (R q) (fun i Z => -S q i Z j*T q i Z) X) -
        AngleMix.posterior w (R q) (fun i Z => -S q i Z j) X *
          AngleMix.posterior w (R q) (T q) X| ≤
        (CD+2*CS*CT)*(1+r2 X)^3 := by
      calc
        _ ≤ |AngleMix.posterior w (R q) (fun i Z => D j (T q i) Z) X +
              AngleMix.posterior w (R q) (fun i Z => -S q i Z j*T q i Z) X| +
              |AngleMix.posterior w (R q) (fun i Z => -S q i Z j) X *
                AngleMix.posterior w (R q) (T q) X| := abs_sub _ _
        _ ≤ |AngleMix.posterior w (R q) (fun i Z => D j (T q i) Z) X| +
              |AngleMix.posterior w (R q) (fun i Z => -S q i Z j*T q i Z) X| +
              |AngleMix.posterior w (R q) (fun i Z => -S q i Z j) X *
                AngleMix.posterior w (R q) (T q) X| := by linarith [hsum]
        _ ≤ (CD + CS*CT + CS*CT)*(1+r2 X)^3 := by
          calc
            _ ≤ CD*(1+r2 X)^3 + CS*CT*(1+r2 X)^3 +
                CS*CT*(1+r2 X)^3 := add_le_add (add_le_add h0' h1') hmul
            _ = (CD + CS*CT + CS*CT)*(1+r2 X)^3 := by ring
        _ = (CD+2*CS*CT)*(1+r2 X)^3 := by ring
    simpa [hCgrad] using hfinal
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨(d:ℝ)*CVD*CS, by positivity, fun q hq i X => ?_⟩
    have hcoords := fun j => hp q hq X j
    rw [Real.norm_eq_abs]
    unfold dotD
    calc
      |∑ j, Vdot q i j * observedNegativeScoreD w (R q) (S q) X j| ≤
          ∑ j, |Vdot q i j * observedNegativeScoreD w (R q) (S q) X j| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, CVD*CS*(1+r2 X) := by
        apply Finset.sum_le_sum
        intro j hj
        rw [abs_mul]
        calc
          abs (Vdot q i j)*abs (observedNegativeScoreD w (R q) (S q) X j) ≤
              CVD*|observedNegativeScoreD w (R q) (S q) X j| :=
                mul_le_mul_of_nonneg_right (hVDot q hq i j) (abs_nonneg _)
          _ ≤ CVD*(CS*(1+r2 X)) :=
                mul_le_mul_of_nonneg_left (hcoords j) hCVD
          _ = CVD*CS*(1+r2 X) := by ring
      _ = (d:ℝ)*CVD*CS*(1+r2 X) := by simp; ring
      _ ≤ ((d:ℝ)*CVD*CS)*(1+r2 X)^3 := by
        have hbase : 0 ≤ 1+r2 X := by have := r2_nonneg X; linarith
        have hp : 1+r2 X ≤ (1+r2 X)^3 := by
          calc
            1+r2 X = (1+r2 X)*1 := by ring
            _ ≤ (1+r2 X)*(1+r2 X)^2 :=
              mul_le_mul_of_nonneg_left (one_le_pow₀ (hb X)) hbase
            _ = (1+r2 X)^3 := by ring
        exact mul_le_mul_of_nonneg_left hp (by positivity)
  · refine ⟨(d:ℝ)*CT*CV*CS, by positivity, fun q hq i X => ?_⟩
    have hcoords := fun j => hp q hq X j
    have hdot : |dotD (V q i) (observedNegativeScoreD w (R q) (S q) X)| ≤
        (d:ℝ)*CV*CS*(1+r2 X) := by
      unfold dotD
      calc
        |∑ j, V q i j * observedNegativeScoreD w (R q) (S q) X j| ≤
            ∑ j, |V q i j * observedNegativeScoreD w (R q) (S q) X j| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j, CV*CS*(1+r2 X) := by
          apply Finset.sum_le_sum
          intro j hj
          rw [abs_mul]
          calc
            abs (V q i j)*abs (observedNegativeScoreD w (R q) (S q) X j) ≤
                CV*|observedNegativeScoreD w (R q) (S q) X j| :=
                  mul_le_mul_of_nonneg_right (hV q hq i j) (abs_nonneg _)
            _ ≤ CV*(CS*(1+r2 X)) := mul_le_mul_of_nonneg_left (hcoords j) hCV
            _ = CV*CS*(1+r2 X) := by ring
        _ = (d:ℝ)*CV*CS*(1+r2 X) := by simp; ring
    rw [Real.norm_eq_abs, abs_mul]
    calc
      abs (T q i X) * abs (dotD (V q i) (observedNegativeScoreD w (R q) (S q) X)) ≤
          (CT*(1+r2 X)^2)*((d:ℝ)*CV*CS*(1+r2 X)) :=
            calc
              abs (T q i X)*abs (dotD (V q i) (observedNegativeScoreD w (R q) (S q) X)) ≤
                  (CT*(1+r2 X)^2)*abs (dotD (V q i) (observedNegativeScoreD w (R q) (S q) X)) :=
                    mul_le_mul_of_nonneg_right (hT q hq i X) (abs_nonneg _)
              _ ≤ (CT*(1+r2 X)^2)*((d:ℝ)*CV*CS*(1+r2 X)) :=
                    mul_le_mul_of_nonneg_left hdot (by positivity)
      _ = (d:ℝ)*CT*CV*CS*(1+r2 X)^3 := by ring
  · refine ⟨(d:ℝ)*CV*Cgrad, by positivity, fun q hq i X => ?_⟩
    rw [Real.norm_eq_abs]
    unfold dotD
    calc
      |∑ j, V q i j * gradD (AngleMix.posterior w (R q) (T q)) X j| ≤
          ∑ j, |V q i j * gradD (AngleMix.posterior w (R q) (T q)) X j| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, CV*Cgrad*(1+r2 X)^3 := by
        apply Finset.sum_le_sum
        intro j hj
        rw [abs_mul]
        calc
          abs (V q i j)*abs (gradD (AngleMix.posterior w (R q) (T q)) X j) ≤
              CV*|gradD (AngleMix.posterior w (R q) (T q)) X j| :=
                mul_le_mul_of_nonneg_right (hV q hq i j) (abs_nonneg _)
          _ ≤ CV*(Cgrad*(1+r2 X)^3) := mul_le_mul_of_nonneg_left (hgrad q hq X j) hCV
          _ = CV*Cgrad*(1+r2 X)^3 := by ring
      _ = (d:ℝ)*CV*Cgrad*(1+r2 X)^3 := by simp; ring

end Flex
end
end Landau.Sharp
