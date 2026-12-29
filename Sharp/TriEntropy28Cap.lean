module
public import Sharp.TriEntropy28Taylor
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

open Landau.Dynamics Landau.Velocity.Atom Landau.Velocity.Walk
open Landau.Angular Landau.Sharp.Dual Landau.Sharp.Dual.Prompt
open TriMoment TriMoment.Rotation
variable {ι : Type} [Fintype ι] {A : Cloud ι 3} {μ : Measure (Space 3)}
variable {s t l δ η : ℝ}

variable {p : ι → ℝ} {v : ι → Tag} {u ε : ℝ}

open TriMoment.Angular (angle)
variable {N : ℕ} {z q Q : ℝ}

open scoped MatrixOrder
variable {a b c d : ℝ}

theorem VecCap.enlarge {X : Point3} (hx : VecCap a X) (ha : a ≤ b) : VecCap b X :=
  fun i => (hx i).trans ha

theorem MatCap.enlarge {P : TriGauss.Mat} (hx : MatCap a P) (ha : a ≤ b) : MatCap b P :=
  fun i j => (hx i j).trans ha

theorem VecCap.add {X Y : Point3} (hx : VecCap a X) (hy : VecCap b Y) :
    VecCap (a+b) (X+Y) :=
  fun i => (abs_add_le _ _).trans (add_le_add (hx i) (hy i))

theorem VecCap.sub {X Y : Point3} (hx : VecCap a X) (hy : VecCap b Y) :
    VecCap (a+b) (X-Y) :=
  fun i => (abs_sub _ _).trans (add_le_add (hx i) (hy i))

theorem VecCap.scale {X : Point3} (hx : VecCap a X) (r : ℝ) : VecCap (|r| * a) (r • X) := by
  intro i
  rw [Pi.smul_apply,smul_eq_mul,abs_mul]
  exact mul_le_mul_of_nonneg_left (hx i) (abs_nonneg _)

theorem VecCap.pick {X : Point3} (hx : VecCap a X) : VecCap a (TriEntropy.pick X) := by
  have hz := (abs_nonneg _).trans (hx 0)
  intro i
  fin_cases i <;> simp [TriEntropy.pick,hx 0,hz]

theorem cap_of_square {X : Point3} (ha : 0 ≤ a) (hX : lengthSq X ≤ a^2) : VecCap a X := by
  intro i
  refine le_of_sq_le_sq ?_ ha
  rw [sq_abs]
  refine le_trans ?_ hX
  unfold lengthSq
  fin_cases i
  · change X 0^2 ≤ _;linarith only [sq_nonneg (X 1),sq_nonneg (X 2)]
  · change X 1^2 ≤ _;linarith only [sq_nonneg (X 0),sq_nonneg (X 2)]
  · change X 2^2 ≤ _;linarith only [sq_nonneg (X 0),sq_nonneg (X 1)]

theorem cap_of_diag {P : TriGauss.Mat} (hp : P.PosDef)
    (ha : ∀ j, P j j ≤ a) : MatCap a P := by
  intro i j
  let e (k : Fin 3) : Point3 := Pi.single k 1
  have he (k l : Fin 3) : e k ⬝ᵥ (P *ᵥ e l) = P k l := by
    unfold e
    rw [single_dotProduct]
    simp [Matrix.mulVec]
  have h1 := hp.posSemidef.dotProduct_mulVec_nonneg (e i + e j)
  have h2 := hp.posSemidef.dotProduct_mulVec_nonneg (e i - e j)
  simp only [star_trivial,Matrix.mulVec_add,Matrix.mulVec_sub,add_dotProduct,sub_dotProduct,
    dotProduct_add,dotProduct_sub,he] at h1 h2
  have hji : P j i = P i j := congrFun (congrFun hp.isHermitian.isSymm i) j
  rw [hji] at h1 h2
  exact abs_le.mpr ⟨by linarith only [h1,ha i,ha j],by linarith only [h2,ha i,ha j]⟩

theorem cap_of_order {P : TriGauss.Mat} (hp : P.PosDef)
    (ha : P ≤ a • (1:TriGauss.Mat)) : MatCap a P := by
  apply cap_of_diag hp
  intro j
  have ht := (Matrix.le_iff.mp ha).diag_nonneg (i:=j)
  simpa only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply_eq,
    mul_one,sub_nonneg] using ht

#print axioms cap_of_square
#print axioms cap_of_order

end TriEntropy
end
end Landau.Sharp
