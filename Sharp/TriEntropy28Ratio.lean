module
public import Sharp.TriEntropy28Gibbs
public import Sharp.TriSpeed28Order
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

variable {P : TriGauss.Mat}

def halfBill (P : TriGauss.Mat) (v : Point3) :=
  vdot v (P⁻¹ *ᵥ v) / 2

theorem expand_bill (hp : P.PosDef) (Z v : Point3) (t : ℝ) :
    halfBill P (Z+t • v) =
      halfBill P Z + t * dot3 v (P⁻¹ *ᵥ Z) + t^2 * halfBill P v := by
  change ((Z+t • v) ⬝ᵥ (P⁻¹ *ᵥ (Z+t • v))) / 2 =
    (Z ⬝ᵥ (P⁻¹ *ᵥ Z))/2 + t * (v ⬝ᵥ (P⁻¹ *ᵥ Z)) + t^2*((v ⬝ᵥ (P⁻¹ *ᵥ v))/2)
  rw [Matrix.mulVec_add,Matrix.mulVec_smul,add_dotProduct,dotProduct_add,
    dotProduct_add,smul_dotProduct,smul_dotProduct,dotProduct_smul,dotProduct_smul,
    hp.inv.isHermitian.isSymm.dotProduct_mulVec_comm (x:=Z) (y:=v)]
  simp only [smul_eq_mul]
  ring

theorem log_kernel (hp : P.PosDef) (Y X : Point3) :
    Real.log (normal P Y X) =
      Real.log (gauss 1 (0:Point3) / Real.sqrt P.det) - halfBill P (X-Y) := by
  have hh := hp.det_pos
  have hg : 0 < gauss 1 (0:Point3) := gauss_pos (x:=(0:Point3)) (by norm_num)
  rw [normal,Real.log_mul (by positivity) (Real.exp_pos _).ne',Real.log_exp,halfBill]
  ring

theorem log_shift (hp : P.PosDef) (Y X V W : Point3) (t : ℝ) :
    Real.log (normal P (Y+t • W) (X+t • V)) - Real.log (normal P Y X) =
      t * dot3 W (score P Y X) - t * dot3 V (score P Y X) - t^2 * halfBill P (V-W) := by
  rw [log_kernel hp,log_kernel hp,show X+t • V-(Y+t • W) = X-Y+t • (V-W)
    by rw [smul_sub]; abel, expand_bill hp]
  have he : dot3 (V-W) (P⁻¹ *ᵥ (X-Y)) = dot3 V (score P Y X) - dot3 W (score P Y X) :=
    vdot_sub_left _ _ _
  rw [he]
  ring

variable {C : Fin n → TriGauss.Mat} {Y V : Fin n → Point3} {K : ℝ}

def Capped (C : Fin n → TriGauss.Mat) (V : Fin n → Point3) (K : ℝ) :=
  ∀ i j, halfBill (C j) (V i - V j) ≤ K

def drift (w : Fin n → ℝ) (C : Fin n → TriGauss.Mat) (Y V : Fin n → Point3) :=
  numerator w (kernel C Y) (velocityScore3 V (field C Y))

theorem scalar_projection (w : Fin n → ℝ) (R : Fin n → Point3 → ℝ)
    (S : Fin n → Point3 → Point3) (X v : Point3) (h : 0 < density w R X) :
    ∑ j, w j*R j X * dot3 v (S j X) =
      -(density w R X * dot3 v (observedNegativeScore3 w R S X)) := by
  simp only [dot3,observedNegativeScore3,posterior,numerator,Finset.mul_sum]
  rw [Finset.sum_comm,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_neg,mul_neg,neg_neg,mul_left_comm,mul_div_cancel₀ _ h.ne',Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

#print axioms log_shift
#print axioms scalar_projection

end TriEntropy
end
end Landau.Sharp
