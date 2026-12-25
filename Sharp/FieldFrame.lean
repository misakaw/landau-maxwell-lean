module
public import Sharp.FullMatrix
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped Matrix ContDiff
open Landau.Angular
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {d : ℕ}
variable {u : Space d → ℝ} (M : Space d) (q : ℝ) (x : Space d)

def hessMatrix (u : Space d → ℝ) (x : Space d) : Mat d :=
  Matrix.of fun i j => D i (D j u) x

def fisherMatrix (u : Space d → ℝ) (M : Space d) (q : ℝ) (x : Space d) : Mat d :=
  rateMatrix M x (gradientOf u x) (hessMatrix u x) q

theorem hess_symm (hu : ContDiff ℝ ∞ u) : (hessMatrix u x)ᵀ = hessMatrix u x := by
  ext i j
  exact D_comm j i x hu

def fieldsAt : Matrix (Channel d) (Fin d) ℝ :=
  Matrix.of fun c i => X c (fun y => y i) x

def weightedJet (u : Space d → ℝ) : Matrix (Fin d) (Channel d) ℝ :=
  Matrix.of fun i c => weights M q c * D i (X c u) x

theorem fields_apply (c : Channel d) (f : Space d → ℝ) :
    (∑ i, fieldsAt x c i * D i f x) = X c f x := by
  rcases c with j | ⟨j,k⟩
  · simp [fieldsAt,X,direction,Direction.act,D_coord]
  simp [fieldsAt,X,direction,Direction.act,D_coord,rot,sub_mul,Finset.sum_sub_distrib]

theorem fields_jet (u : Space d → ℝ) (a b : Channel d) :
    (fieldsAt x * weightedJet M q x u) a b = weights M q b * X a (X b u) x := by
  rw [Matrix.mul_apply,← fields_apply x a,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

private theorem half_row (A : Arr d) (hA : ∀ k l, A l k = -A k l) (j : Fin d) :
    half (fun k l => A k l * (x k * (if l = j then 1 else 0) -
      x l * (if k = j then 1 else 0))) = ∑ k, x k * A k j := by
  simp [half,mul_sub,Finset.sum_sub_distrib]
  have h : (∑ k, A j k * x k) = -∑ k, x k * A k j := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ => by rw [hA k j]; ring
  rw [h]
  simp only [mul_comm]
  ring

private theorem rot_row (hu : ContDiff ℝ ∞ u) (i j : Fin d) :
    (∑ k, x k * D i (rot k j u) x) =
      dot x x * D i (D j u) x - (∑ k, D i (D k u) x * x k) * x j +
      x i * D j u x - dot x (gradientOf u x) * (if i = j then 1 else 0) := by
  have he (k : Fin d) :
      x k * D i (rot k j u) x =
      x k * x k * D i (D j u) x - D i (D k u) x * x k * x j +
      (if i = k then x k * D j u x else 0) -
      x k * D k u x * (if i = j then 1 else 0) := by
    rw [D_rot _ _ _ _ hu,rot,D_comm j i x hu,D_comm k i x hu]
    split_ifs <;> ring
  simp only [he,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.sum_mul,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true,dot,gradientOf]

/-- The matrix of the physical formula factors through the original
ordered coordinate and rotation fields, with their original weights. -/
theorem jet_fields (hu : ContDiff ℝ ∞ u) :
    weightedJet M q x u * fieldsAt x = fisherMatrix u M q x := by
  ext i j
  have he : (weightedJet M q x u * fieldsAt x) i j =
      ∑ c, weights M q c * (D i (X c u) x * fieldsAt x c j) := by
    simp only [Matrix.mul_apply,weightedJet,Matrix.of_apply,mul_assoc]
  rw [he,sum_weights]
  have hrot : (half fun k l => D i (X (.inr (k,l)) u) x *
      fieldsAt x (.inr (k,l)) j) = ∑ k, x k * D i (rot k j u) x := by
    simp only [fieldsAt,Matrix.of_apply,X,direction,Direction.act]
    have hr (k l : Fin d) : rot k l (fun y : Space d => y j) x =
        x k * (if l = j then 1 else 0) - x l * (if k = j then 1 else 0) := by
      rw [rot,D_coord,D_coord]
    simp_rw [hr]
    exact half_row x (fun k l => D i (rot k l u) x)
      (fun k l => by rw [rot_flip k l,D_neg]) j
  rw [hrot,rot_row x hu]
  have hc : (∑ k, M k * (D i (X (.inl k) u) x * fieldsAt x (.inl k) j)) =
      M j * D i (D j u) x := by
    simp [fieldsAt,X,direction,Direction.act,D_coord]
  rw [hc]
  simp only [fisherMatrix,rateMatrix,fullMatrix,mul_add,Matrix.mul_diagonal,
    Matrix.mul_smul,mul_sub,mul_one,Matrix.mul_vecMulVec,Matrix.sub_apply,
    Matrix.add_apply,Matrix.smul_apply,Matrix.vecMulVec_apply,smul_eq_mul,
    Matrix.one_apply,hessMatrix,Matrix.of_apply,gradientOf,Matrix.mulVec,dotProduct,dot]
  ring

theorem trace_fields (hu : ContDiff ℝ ∞ u) :
    (fisherMatrix u M q x).trace =
      ∑ c, weights M q c * X c (X c u) x := by
  rw [← jet_fields M q x hu,Matrix.trace_mul_comm]
  simp only [Matrix.trace, Matrix.diag_apply,fields_jet]

theorem trace_square_fields (hu : ContDiff ℝ ∞ u) :
    ((fisherMatrix u M q x)*(fisherMatrix u M q x)).trace =
      ∑ a, weights M q a * ∑ b, weights M q b * (X a (X b u) x * X b (X a u) x) := by
  let A := weightedJet M q x u
  let B := fieldsAt x
  have ht : (A*B*(A*B)).trace = (B*A*(B*A)).trace := by
    rw [← Matrix.mul_assoc,Matrix.trace_mul_comm _ B]
    simp only [Matrix.mul_assoc]
  rw [← jet_fields M q x hu,ht]
  simp only [A,B,Matrix.trace,Matrix.diag_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.mul_apply,Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [fields_jet,fields_jet]
  ring

#print axioms jet_fields
#print axioms trace_fields
#print axioms trace_square_fields
end
end Landau.Sharp
