module
public import Sharp.AngleMix28GaussianPath
public import Sharp.TiltMixed28Components
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace AngleMix

variable {n : ℕ}

theorem HasPolynomialGrowth.neg {f : Point2 → ℝ} {k : ℕ}
    (hf : HasPolynomialGrowth f k) :
    HasPolynomialGrowth (fun x => -f x) k := by
  rcases hf with ⟨C,hC,hf⟩
  refine ⟨C,hC,fun x => ?_⟩
  simpa only [norm_neg] using hf x

theorem HasPolynomialGrowth.const_mul {f : Point2 → ℝ} {k : ℕ}
    (hf : HasPolynomialGrowth f k) (c : ℝ) :
    HasPolynomialGrowth (fun x => c * f x) k := by
  rcases hf with ⟨C,hC,hf⟩
  refine ⟨|c| * C, mul_nonneg (abs_nonneg _) hC, fun x => ?_⟩
  rw [norm_mul, Real.norm_eq_abs]
  calc
    |c| * ‖f x‖ ≤ |c| * (C * (1+r2 x)^k) :=
      mul_le_mul_of_nonneg_left (hf x) (abs_nonneg _)
    _ = (|c| * C) * (1+r2 x)^k := by ring

theorem HasPolynomialGrowth.add {f g : Point2 → ℝ} {k : ℕ}
    (hf : HasPolynomialGrowth f k) (hg : HasPolynomialGrowth g k) :
    HasPolynomialGrowth (fun x => f x + g x) k := by
  rcases hf with ⟨C,hC,hf⟩
  rcases hg with ⟨D,hD,hg⟩
  refine ⟨C+D, add_nonneg hC hD, fun x => ?_⟩
  calc
    ‖f x + g x‖ ≤ ‖f x‖ + ‖g x‖ := norm_add_le _ _
    _ ≤ C * (1 + r2 x)^k + D * (1 + r2 x)^k := add_le_add (hf x) (hg x)
    _ = (C+D) * (1 + r2 x)^k := by ring

theorem HasPolynomialGrowth.mul {f g : Point2 → ℝ} {k l : ℕ}
    (hf : HasPolynomialGrowth f k) (hg : HasPolynomialGrowth g l) :
    HasPolynomialGrowth (fun x => f x * g x) (k+l) := by
  rcases hf with ⟨C,hC,hf⟩
  rcases hg with ⟨D,hD,hg⟩
  refine ⟨C*D,mul_nonneg hC hD,fun x => ?_⟩
  have hb : 0 ≤ 1 + r2 x := by have := r2_nonneg x; linarith
  calc
    ‖f x * g x‖ = ‖f x‖ * ‖g x‖ := norm_mul _ _
    _ ≤ (C*(1+r2 x)^k) * (D*(1+r2 x)^l) := mul_le_mul (hf x) (hg x)
        (norm_nonneg _) (mul_nonneg hC (pow_nonneg hb _))
    _ = (C*D) * (1+r2 x)^(k+l) := by rw [pow_add]; ring

theorem HasPolynomialGrowth.sum {ι : Type*} [Fintype ι]
    (f : ι → Point2 → ℝ) (k : ℕ)
    (hf : ∀ i, HasPolynomialGrowth (f i) k) :
    HasPolynomialGrowth (fun x => ∑ i, f i x) k := by
  classical
  let C : ι → ℝ := fun i => Classical.choose (hf i)
  have hC : ∀ i, 0 ≤ C i := fun i => (Classical.choose_spec (hf i)).1
  have hbound : ∀ i x, ‖f i x‖ ≤ C i * (1+r2 x)^k := by
    intro i x
    exact (Classical.choose_spec (hf i)).2 x
  refine ⟨∑ i, C i, Finset.sum_nonneg fun i _ => hC i, fun x => ?_⟩
  calc
    ‖∑ i, f i x‖ ≤ ∑ i, ‖f i x‖ := norm_sum_le _ _
    _ ≤ ∑ i, C i * (1+r2 x)^k := Finset.sum_le_sum fun i _ => hbound i x
    _ = (∑ i, C i) * (1+r2 x)^k := by rw [Finset.sum_mul]

theorem HasPolynomialGrowth.constant (c : ℝ) (k : ℕ) :
    HasPolynomialGrowth (fun _ : Point2 => c) k := by
  refine ⟨|c|,abs_nonneg _,fun x => ?_⟩
  rw [Real.norm_eq_abs]
  have hb : 1 ≤ 1+r2 x := by have := r2_nonneg x; linarith
  exact le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ hb)

theorem HasPolynomialGrowth.dot2_coordinates
    (u : Fin 2 → ℝ) (f : Point2 → Fin 2 → ℝ) (k : ℕ)
    (hf : ∀ j, HasPolynomialGrowth (fun x => f x j) k) :
    HasPolynomialGrowth (fun x => dot2 u (f x)) k := by
  simpa only [dot2] using HasPolynomialGrowth.sum
    (fun j x => u j * f x j) k (fun j => (hf j).const_mul (u j))

/-- A posterior average preserves polynomial growth when the mixture weights
form a genuine positive finite Bayes law at every observation. -/
theorem posterior_hasPolynomialGrowth
    (w : Fin n → ℝ) (r : Fin n → Point2 → ℝ)
    (f : Fin n → Point2 → ℝ) (k : ℕ)
    (hpos : ∀ x, TiltMixed.Positive w r x)
    (hf : ∀ i, HasPolynomialGrowth (f i) k) :
    HasPolynomialGrowth (AngleMix.posterior w r f) k := by
  classical
  let C : Fin n → ℝ := fun i => Classical.choose (hf i)
  have hC : ∀ i, 0 ≤ C i := fun i => (Classical.choose_spec (hf i)).1
  have hbound : ∀ i x, ‖f i x‖ ≤ C i * (1+r2 x)^k := by
    intro i x
    exact (Classical.choose_spec (hf i)).2 x
  refine ⟨∑ i, C i, Finset.sum_nonneg fun i _ => hC i, fun x => ?_⟩
  let Ctot := ∑ i, C i
  have hCi : ∀ i, C i ≤ Ctot := by
    intro i
    dsimp [Ctot]
    exact Finset.single_le_sum (fun j _ => hC j) (Finset.mem_univ i)
  have hbase : 0 ≤ 1+r2 x := by have hx := r2_nonneg x; linarith
  have hpoly : 0 ≤ (1+r2 x)^k := pow_nonneg hbase _
  rw [AngleMix.posterior_eq_sum_weights]
  have hweight (i : Fin n) : 0 ≤ AngleMix.posteriorWeight w r i x := (hpos x).weights i
  calc
    ‖∑ i, AngleMix.posteriorWeight w r i x * f i x‖ ≤
        ∑ i, ‖AngleMix.posteriorWeight w r i x * f i x‖ := norm_sum_le _ _
    _ ≤ ∑ i, AngleMix.posteriorWeight w r i x * (Ctot * (1+r2 x)^k) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hweight i)]
      exact mul_le_mul_of_nonneg_left
        ((hbound i x).trans (show C i * (1+r2 x)^k ≤ Ctot * (1+r2 x)^k from
          mul_le_mul_of_nonneg_right (hCi i) hpoly)) (hweight i)
    _ = (∑ i, AngleMix.posteriorWeight w r i x) * (Ctot * (1+r2 x)^k) := by
      rw [← Finset.sum_mul]
    _ = Ctot * (1+r2 x)^k := by
      rw [AngleMix.posteriorWeight_sum w r x (hpos x).pos.ne']
      ring

theorem integrable_product_of_envelope_growth
    {f g : Point2 → ℝ} {k : ℕ}
    (hf : HasGaussianEnvelope f) (hg : HasPolynomialGrowth g k)
    (hm : AEStronglyMeasurable (fun x => f x * g x) volume) :
    Integrable (fun x => f x * g x) volume := by
  rcases hf with ⟨a,A,ha,hA,hf⟩
  rcases hg with ⟨C,hC,hg⟩
  have hbound : ∀ x, ‖f x * g x‖ ≤ (A*C) * (1+r2 x)^k * Real.exp (-a*r2 x) := by
    intro x
    calc
      ‖f x * g x‖ = ‖f x‖ * ‖g x‖ := norm_mul _ _
      _ ≤ (A*Real.exp (-a*r2 x)) * (C*(1+r2 x)^k) :=
        mul_le_mul (hf x) (hg x) (norm_nonneg _)
          (mul_nonneg hA (Real.exp_nonneg _))
      _ = (A*C) * (1+r2 x)^k * Real.exp (-a*r2 x) := by ring
  exact integrable_of_polynomial_gaussian_bound _ k a (A*C) ha
    (mul_nonneg hA hC) hm hbound

/-- Integrability of a finite Gaussian numerator from component Gaussian tails
and polynomial growth of the label observable. -/
theorem integrable_numerator_of_envelopes
    {w : Fin n → ℝ} {r f : Fin n → Point2 → ℝ} {k : ℕ}
    (hr : ∀ i, HasGaussianEnvelope (r i))
    (hf : ∀ i, HasPolynomialGrowth (f i) k)
    (hm : ∀ i, AEStronglyMeasurable (fun x => r i x * f i x) volume) :
    Integrable (fun x => numerator w r f x) volume := by
  have hterm : ∀ i, Integrable (fun x => r i x * f i x) volume :=
    fun i => integrable_product_of_envelope_growth (hr i) (hf i) (hm i)
  have hsum : Integrable (fun x => ∑ i, w i * (r i x * f i x)) volume :=
    integrable_finsetSum _ (fun i _ => (hterm i).const_mul (w i))
  have heq : (fun x => numerator w r f x) =
      (fun x => ∑ i, w i * (r i x * f i x)) := by
    funext x
    unfold numerator
    congr 1
    funext i
    ring
  rw [heq]
  exact hsum

/-- The two-coordinate scalar product preserves the same polynomial order. -/
theorem velocityScore_hasPolynomialGrowth
    (v : Fin 2 → ℝ) (S : Point2 → Fin 2 → ℝ) (k : ℕ)
    (hS : ∀ j, HasPolynomialGrowth (fun x => S x j) k) :
    HasPolynomialGrowth (fun x => dot2 v (S x)) k :=
  HasPolynomialGrowth.dot2_coordinates v S k hS

end AngleMix

namespace TiltMixed

open AngleMix

variable {n : ℕ} {w : Fin n → ℝ}
    {R : ℝ → Fin n → Point2 → ℝ}
    {V W : ℝ → Fin n → Fin 2 → ℝ}
    {S : ℝ → Fin n → Point2 → Fin 2 → ℝ}
    {T : ℝ → Fin n → Point2 → ℝ} {s : ℝ}

theorem integrable_terms_of_polynomial_gaussian_bounds
    (hR : ∀ i, HasGaussianEnvelope (R s i))
    (hS : ∀ i j, HasPolynomialGrowth (fun x => S s i x j) 1)
    (hT : ∀ i, HasPolynomialGrowth (T s i) 2)
    (hpos : ∀ x, Positive w (R s) x)
    (hfirst : ∀ i, AEStronglyMeasurable (fun x =>
      R s i x * dot2 (W s i) (observedNegativeScore w R S s x)) volume)
    (hsecond : ∀ i, AEStronglyMeasurable (fun x =>
      R s i x * (T s i x * dot2 (V s i) (observedNegativeScore w R S s x))) volume)
    (hthird : ∀ i, AEStronglyMeasurable (fun x =>
      R s i x * (T s i x * AngleMix.posterior w (R s)
        (fun j y => velocityScore V S s j y) x)) volume) :
    Integrable (firstTerm w R W S s) volume ∧
      Integrable (secondTerm w R V S T s) volume ∧
      Integrable (thirdTerm w R V S T s) volume := by
  have hposteriorS (j : Fin 2) : HasPolynomialGrowth
      (AngleMix.posterior w (R s) (fun i x => S s i x j)) 1 :=
    posterior_hasPolynomialGrowth w (R s) (fun i x => S s i x j) 1 hpos
      (fun i => hS i j)
  have hobs (j : Fin 2) : HasPolynomialGrowth
      (fun x => observedNegativeScore w R S s x j) 1 := by
    simpa [observedNegativeScore] using (hposteriorS j).neg
  have hvelocityScore (i : Fin n) : HasPolynomialGrowth
      (fun x => velocityScore V S s i x) 1 := by
    unfold velocityScore
    exact HasPolynomialGrowth.dot2_coordinates (V s i)
      (fun x j => S s i x j) 1 (fun j => hS i j)
  have hposteriorVelocity : HasPolynomialGrowth
      (AngleMix.posterior w (R s) (fun i x => velocityScore V S s i x)) 1 :=
    posterior_hasPolynomialGrowth w (R s) (fun i x => velocityScore V S s i x) 1
      hpos hvelocityScore
  have hfirstGrowth (i : Fin n) : HasPolynomialGrowth
      (fun x => dot2 (W s i) (observedNegativeScore w R S s x)) 1 := by
    exact HasPolynomialGrowth.dot2_coordinates (W s i)
      (observedNegativeScore w R S s) 1 hobs
  have hsecondGrowth (i : Fin n) : HasPolynomialGrowth
      (fun x => T s i x * dot2 (V s i) (observedNegativeScore w R S s x)) 3 := by
    exact (hT i).mul (HasPolynomialGrowth.dot2_coordinates (V s i)
      (observedNegativeScore w R S s) 1 hobs)
  have hthirdGrowth (i : Fin n) : HasPolynomialGrowth
      (fun x => T s i x * AngleMix.posterior w (R s)
        (fun j y => velocityScore V S s j y) x) 3 :=
    (hT i).mul hposteriorVelocity
  have hfirst' := integrable_numerator_of_envelopes (w:=w) (r:=R s)
    (f:=fun i x => dot2 (W s i) (observedNegativeScore w R S s x))
    (k:=1) hR hfirstGrowth hfirst
  have hsecond' := integrable_numerator_of_envelopes (w:=w) (r:=R s)
    (f:=fun i x => T s i x * dot2 (V s i) (observedNegativeScore w R S s x))
    (k:=3) hR hsecondGrowth hsecond
  have hthirdNum := integrable_numerator_of_envelopes (w:=w) (r:=R s)
    (f:=fun i x => T s i x * AngleMix.posterior w (R s)
      (fun j y => velocityScore V S s j y) x)
    (k:=3) hR hthirdGrowth hthird
  have hthirdEq : thirdTerm w R V S T s =
      (fun x => numerator w (R s) (fun i y => T s i y *
        AngleMix.posterior w (R s) (fun j z => velocityScore V S s j z) x) x) := by
    funext x
    unfold thirdTerm jointPosteriorProduct numerator
    apply Finset.sum_congr rfl
    intro i hi
    ring
  change Integrable (fun x => numerator w (R s)
      (fun i y => dot2 (W s i) (observedNegativeScore w R S s y)) x) volume ∧
    Integrable (fun x => numerator w (R s)
      (fun i y => T s i y * dot2 (V s i) (observedNegativeScore w R S s y)) x) volume ∧
    Integrable (fun x => thirdTerm w R V S T s x) volume
  refine ⟨hfirst', hsecond', ?_⟩
  rw [hthirdEq]
  exact hthirdNum

theorem mixedScoreValue_eq_integrals
    (μ : Measure Point2) :
    mixedScoreValue μ w R V W S T s =
      (∫ x, firstTerm w R W S s x ∂μ) +
        (∫ x, secondTerm w R V S T s x ∂μ) +
        (∫ x, thirdTerm w R V S T s x ∂μ) := by
  unfold mixedScoreValue mixIntegral firstTerm secondTerm thirdTerm
  rfl

end TiltMixed

end
end Landau.Sharp
