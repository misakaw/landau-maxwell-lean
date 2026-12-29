module
public import Sharp.TriEntropy28Isometry
public import Sharp.TriEntropy28Probe
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory TriEntropy
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace TriGauss

/-- The integrated coordinate test is unchanged up to sign when written
as a posterior pairing. Integrability follows from positive definiteness
and the finite list of Gaussian components. -/
theorem gaussian_component_pair_square_bound {n : ℕ}
    (P : Fin n → Mat) (Y : Fin n → Point) (w H : Fin n → ℝ)
    (hP : ∀ i, (P i).PosDef) (hw : ∀ i, 0 ≤ w i)
    (hwSum : ∑ i, w i = 1) (j : Fin 3) :
    (2*∑ i, w i * (∫ X : Point, normal (P i) (Y i) X * H i *
      AngleMix.posterior w (fun k Z => normal (P k) (Y k) Z)
        (fun k Z => score (P k) (Y k) Z j) X))^2 ≤
      (∑ i, w i*(H i)^2) * (∑ i, w i*((P i)⁻¹) j j) := by
  have h : Proper w P := ⟨hw,hwSum,hP⟩
  have hb := h.direct_bound Y H j
  let G : Point → ℝ := AngleMix.posterior w (kernel P Y) (fun k Z => field P Y k Z j)
  have hi (i : Fin n) :
      probe (P i) (Y i) (column j H i) (observation w P Y) =
        -(∫ X, normal (P i) (Y i) X * H i * G X) := by
    rw [probe,← integral_neg]
    apply integral_congr_ae
    filter_upwards with X
    rw [dot_column]
    change _ * (H i * (-G X)) = _
    ring
  rw [h.action_eq] at hb
  simp only [hi,mul_neg,Finset.sum_neg_distrib,neg_sq] at hb
  exact hb

/-- The same coordinate estimate in the first term of the entropy derivative. -/
theorem gaussian_firstTerm3_axis_square_bound {n : ℕ}
    (P : Fin n → Mat) (Y : Fin n → Point) (w H : Fin n → ℝ)
    (hP : ∀ i, (P i).PosDef) (hw : ∀ i, 0 ≤ w i)
    (hwSum : ∑ i, w i = 1) (j : Fin 3) :
    (2*(∫ X : Point, TriBayes.firstTerm3 w
      (fun i X => normal (P i) (Y i) X)
      (fun i => Pi.single j (H i))
      (fun i X => score (P i) (Y i) X) X))^2 ≤
      (∑ i, w i*(H i)^2) * (∑ i, w i*((P i)⁻¹) j j) := by
  have h : Proper w P := ⟨hw,hwSum,hP⟩
  exact h.direct_bound Y H j

#print axioms gaussian_component_pair_square_bound
#print axioms gaussian_firstTerm3_axis_square_bound

end TriGauss
end
end Landau.Sharp
