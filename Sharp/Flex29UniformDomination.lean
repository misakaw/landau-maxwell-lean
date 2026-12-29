module
public import Sharp.Flex29Differential
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Filter Topology Set
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Flex
variable {d : ℕ}

/-- A common Gaussian envelope for all labels and all parameters in `K`. -/
def UniformGaussianEnvelopeD {n : ℕ} (K : Set ℝ)
    (R : ℝ → Fin n → Space d → ℝ) : Prop :=
  ∃ a C : ℝ, 0 < a ∧ 0 ≤ C ∧
    ∀ t ∈ K, ∀ i X, ‖R t i X‖ ≤ C * Real.exp (-a * r2 X)

/-- A polynomial bound uniform in parameter and mixture label. -/
def UniformPolynomialBoundD {n : ℕ} (K : Set ℝ)
    (f : ℝ → Fin n → Space d → ℝ) (k : ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    ∀ t ∈ K, ∀ i X, ‖f t i X‖ ≤ C * (1 + r2 X)^k

private theorem numerator_uniform_boundD {n : ℕ} {w : Fin n → ℝ}
    {R f : ℝ → Fin n → Space d → ℝ} {K : Set ℝ} {k : ℕ}
    (a CR CF : ℝ) (_ha : 0 < a) (hCR : 0 ≤ CR) (_hCF : 0 ≤ CF)
    (hR : ∀ t ∈ K, ∀ i X, ‖R t i X‖ ≤ CR * Real.exp (-a * r2 X))
    (hf : ∀ t ∈ K, ∀ i X, ‖f t i X‖ ≤ CF * (1 + r2 X)^k)
    (t : ℝ) (ht : t ∈ K) (X : Space d) :
    |AngleMix.numerator w (R t) (f t) X| ≤
      (∑ i, |w i|) * (CR * CF) * (1 + r2 X)^k * Real.exp (-a * r2 X) := by
  have hpoly : 0 ≤ (1 + r2 X)^k := by
    have hbase : 0 ≤ 1 + r2 X := by have := r2_nonneg X; linarith
    exact pow_nonneg hbase _
  have hterm (i : Fin n) :
      ‖w i * R t i X * f t i X‖ ≤
        |w i| * (CR * CF * (1 + r2 X)^k * Real.exp (-a * r2 X)) := by
    calc
      ‖w i * R t i X * f t i X‖ = |w i| * ‖R t i X‖ * ‖f t i X‖ := by
        rw [norm_mul,norm_mul,Real.norm_eq_abs]
      _ ≤ |w i| * (CR * Real.exp (-a * r2 X)) *
            (CF * (1 + r2 X)^k) := by
          gcongr
          · exact hR t ht i X
          · exact hf t ht i X
      _ = |w i| * (CR * CF * (1 + r2 X)^k * Real.exp (-a * r2 X)) := by ring
  change |∑ i, w i * R t i X * f t i X| ≤ _
  calc
    |∑ i, w i * R t i X * f t i X| = ‖∑ i, w i * R t i X * f t i X‖ := by
      rw [Real.norm_eq_abs]
    _ ≤ ∑ i, ‖w i * R t i X * f t i X‖ := norm_sum_le _ _
    _ ≤ ∑ i, |w i| * (CR * CF * (1 + r2 X)^k * Real.exp (-a * r2 X)) :=
      Finset.sum_le_sum fun i _ => hterm i
    _ = (∑ i, |w i|) * (CR * CF * (1 + r2 X)^k * Real.exp (-a * r2 X)) := by
      rw [← Finset.sum_mul]
    _ = (∑ i, |w i|) * (CR * CF) * (1 + r2 X)^k * Real.exp (-a * r2 X) := by ring

theorem dominatedAt3_of_uniformBounds
    {n : ℕ} (w : Fin n → ℝ)
    (R : ℝ → Fin n → Space d → ℝ) (V Vdot : ℝ → Fin n → Space d)
    (S : ℝ → Fin n → Space d → Space d) (T : ℝ → Fin n → Space d → ℝ)
    (gradT : ℝ → Space d → Space d) (l u t : ℝ)
    (hR : UniformGaussianEnvelopeD (Icc l u) R)
    (hA : UniformPolynomialBoundD (Icc l u)
      (fun q i X => dotD (Vdot q i) (observedNegativeScoreD w (R q) (S q) X)) 3)
    (hB : UniformPolynomialBoundD (Icc l u)
      (fun q i X => T q i X * dotD (V q i) (observedNegativeScoreD w (R q) (S q) X)) 3)
    (hC : UniformPolynomialBoundD (Icc l u)
      (fun q i X => dotD (V q i) (gradT q X)) 3)
    (ht : t ∈ Ioo l u) :
    Bayes.DominatedAtD w R V Vdot S T gradT t := by
  rcases hR with ⟨a,CR,ha,hCR,hR⟩
  rcases hA with ⟨CA,hCA,hA⟩
  rcases hB with ⟨CB,hCB,hB⟩
  rcases hC with ⟨CC,hCC,hC⟩
  let W : ℝ := ∑ i, |w i|
  let D : ℝ := W * CR * (CA + CB + CC)
  let bound : Space d → ℝ := fun X => D * (1 + r2 X)^3 * Real.exp (-a * r2 X)
  have hW : 0 ≤ W := by dsimp [W]; exact Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hboundNonneg (X : Space d) : 0 ≤ bound X := by
    dsimp [bound]
    have hx : 0 ≤ 1 + r2 X := by have := r2_nonneg X; linarith
    positivity
  have hboundInt : Integrable bound volume := by
    apply integrable_of_polynomial_gaussian_boundD bound 3 a D ha hD
    · exact (by fun_prop : Continuous bound).aestronglyMeasurable
    · intro X
      rw [Real.norm_eq_abs, abs_of_nonneg (hboundNonneg X)]
  have hinside : ∀ᶠ q in 𝓝 t, q ∈ Icc l u := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with q hq
    exact ⟨hq.1.le,hq.2.le⟩
  refine ⟨bound,hboundInt,?_⟩
  filter_upwards [hinside] with q hq X
  have hNA := numerator_uniform_boundD (w:=w) a CR CA ha hCR hCA hR hA q hq X
  have hNB := numerator_uniform_boundD (w:=w) a CR CB ha hCR hCB hR hB q hq X
  have hNC := numerator_uniform_boundD (w:=w) a CR CC ha hCR hCC hR hC q hq X
  have hNA' :
      |AngleMix.numerator w (R q)
        (fun i Y => dotD (Vdot q i) (observedNegativeScoreD w (R q) (S q) Y)) X| ≤
        (W * CR * CA) * (1 + r2 X)^3 * Real.exp (-a * r2 X) := by
    calc
      _ ≤ (∑ i, |w i|) * (CR * CA) * (1 + r2 X)^3 * Real.exp (-a * r2 X) := hNA
      _ = (W * CR * CA) * (1 + r2 X)^3 * Real.exp (-a * r2 X) := by
        dsimp [W]
        ring
  have hNB' :
      |AngleMix.numerator w (R q)
        (fun i Y => T q i Y * dotD (V q i) (observedNegativeScoreD w (R q) (S q) Y)) X| ≤
        (W * CR * CB) * (1 + r2 X)^3 * Real.exp (-a * r2 X) := by
    calc
      _ ≤ (∑ i, |w i|) * (CR * CB) * (1 + r2 X)^3 * Real.exp (-a * r2 X) := hNB
      _ = (W * CR * CB) * (1 + r2 X)^3 * Real.exp (-a * r2 X) := by
        dsimp [W]
        ring
  have hNC' :
      |AngleMix.numerator w (R q) (fun i Y => dotD (V q i) (gradT q Y)) X| ≤
        (W * CR * CC) * (1 + r2 X)^3 * Real.exp (-a * r2 X) := by
    calc
      _ ≤ (∑ i, |w i|) * (CR * CC) * (1 + r2 X)^3 * Real.exp (-a * r2 X) := hNC
      _ = (W * CR * CC) * (1 + r2 X)^3 * Real.exp (-a * r2 X) := by
        dsimp [W]
        ring
  let termA : ℝ := AngleMix.numerator w (R q)
    (fun i Y => dotD (Vdot q i) (observedNegativeScoreD w (R q) (S q) Y)) X
  let termB : ℝ := AngleMix.numerator w (R q)
    (fun i Y => T q i Y * dotD (V q i) (observedNegativeScoreD w (R q) (S q) Y)) X
  let termC : ℝ := AngleMix.numerator w (R q) (fun i Y => dotD (V q i) (gradT q Y)) X
  have htri : |termA + termB + termC| ≤ |termA| + |termB| + |termC| := by
    calc
      |termA + termB + termC| ≤ |termA + termB| + |termC| := abs_add_le _ _
      _ ≤ |termA| + |termB| + |termC| := by nlinarith [abs_add_le termA termB]
  change |termA + termB + termC| ≤ bound X
  calc
    |termA + termB + termC| ≤ |termA| + |termB| + |termC| := htri
    _ ≤ (W * CR * CA) * (1 + r2 X)^3 * Real.exp (-a * r2 X) +
        (W * CR * CB) * (1 + r2 X)^3 * Real.exp (-a * r2 X) +
        (W * CR * CC) * (1 + r2 X)^3 * Real.exp (-a * r2 X) :=
          add_le_add (add_le_add (by simpa [termA] using hNA')
            (by simpa [termB] using hNB')) (by simpa [termC] using hNC')
    _ = bound X := by
      dsimp [bound,D,W]
      ring

end Flex
end
end Landau.Sharp
