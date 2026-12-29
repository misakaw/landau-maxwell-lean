module
public import Sharp.TriEntropy28Mixed
public import Landau.SourceIntegral
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped Matrix ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 4096

namespace TriEntropy
open TriBayes TriGauss AngleMix

variable {n : ℕ} {w : Fin n → ℝ}

open TriMoment TriMoment.Rotation
variable {C : Fin n → TriGauss.Mat}

def tang (C : Fin n → TriGauss.Mat) (Y V : Fin n → Point3)
    (P : Fin n → TriGauss.Mat) :=
  fun i X => scoreQuadratic (C i) (Y i) (V i) (P i) X

theorem Proper.tang_square (h : Proper w C) (Y V : Fin n → Point3)
    {P : Fin n → TriGauss.Mat} (hp : ∀ i, (P i).IsSymm) (i : Fin n) :
    Mean volume (bill (C i)⁻¹ (V i) + squareTrace (P i) (C i)⁻¹ / 2)
      (fun X => kernel C Y i X * (tang C Y V P i X)^2) :=
  (mean_scoreQuadratic_sq (h.spd i) (Y i) (V i) (P i) (hp i)).congr
    fun _ => mul_comm _ _

theorem Proper.cost_integral {N : ℕ} {Q : Draw N → TriGauss.Mat} (h : Proper (chance N) Q)
    (Y V : Draw N → Point3) {P : Draw N → TriGauss.Mat} (hp : ∀ i, (P i).IsSymm) :
    ∑ i, chance N i * (∫ X, kernel Q Y i X * (tang Q Y V P i X)^2) = cost N Q V P :=
  Finset.sum_congr rfl fun i _ => congrArg (chance N i * ·) (h.tang_square Y V hp i).value

theorem Proper.cost_mean {N : ℕ} {Q : Draw N → TriGauss.Mat} (h : Proper (chance N) Q)
    (Y V : Draw N → Point3) {P : Draw N → TriGauss.Mat} (hp : ∀ i, (P i).IsSymm) :
    Mean volume (cost N Q V P)
      (fun X => ∑ i, chance N i * (kernel Q Y i X * (tang Q Y V P i X)^2)) :=
  Mean.univ fun i => (h.tang_square Y V hp i).scale _

theorem Proper.cost_nonneg {N : ℕ} {Q : Draw N → TriGauss.Mat} (h : Proper (chance N) Q)
    (V : Draw N → Point3) {P : Draw N → TriGauss.Mat} (hp : ∀ i, (P i).IsSymm) :
    0 ≤ cost N Q V P := by
  rw [← (h.cost_mean 0 V hp).value]
  exact integral_nonneg fun _ => Finset.sum_nonneg fun i _ =>
    mul_nonneg (h.wt i) (mul_nonneg (normal_pos (h.spd i) _ _).le (sq_nonneg _))

#print axioms Proper.cost_integral
#print axioms Proper.cost_nonneg

end TriEntropy
end
end Landau.Sharp
