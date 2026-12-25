module
public import Sharp.DiffusionForm
public import Mathlib.Analysis.Matrix.Order
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped MatrixOrder Matrix
open Landau.Angular
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {d : ℕ}
abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℝ

/-- Squared trace estimate with the exact correction for a rank-two skew part. -/
theorem skew_trace (hd : 0 < d) (A : Mat d) (v z : Space d) (r : ℝ)
    (he : ∀ i j, A i j - A j i = r * (v i * z j - v j * z i)) :
    A.trace ^ 2 / (d:ℝ) - r^2 * areaSq v z / 2 ≤ (A*A).trace := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have ht : A.trace ^ 2 / (d:ℝ) ≤ ∑ i, (A i i)^2 := by
    rw [div_le_iff₀ hd']
    simpa [Matrix.trace,Matrix.diag,mul_comm] using
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => A i i) (fun _ => (1:ℝ))
  have hi : (∑ i, (A i i)^2) ≤ ∑ i, ∑ j, (A i j + A j i)^2/4 := by
    refine Finset.sum_le_sum fun i _ => ?_
    refine le_trans (b := (A i i + A i i)^2/4) (le_of_eq (by ring)) ?_
    exact Finset.single_le_sum (f := fun j => (A i j + A j i)^2/4)
      (fun _ _ => by positivity) (Finset.mem_univ i)
  have hh : (∑ i, ∑ j, (A i j + A j i)^2/4) =
      (A*A).trace + r^2 * areaSq v z / 2 := by
    rw [areaSq_eq,half]
    simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Finset.sum_div,
      Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    linarith only [congrArg (fun y : ℝ => y^2) (he i j)]
  linarith only [ht,hi,hh]

private theorem factor {A : Mat d} (hp : A.PosDef) : ∃ C : Mat d, Cᵀ * C = A := by
  let C := CFC.sqrt A
  have hc : Cᵀ = C := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq
  exact ⟨C,by rw [hc]; exact CFC.sqrt_mul_sqrt_self _ hp.posSemidef.nonneg⟩

private theorem factor_pair {A C : Mat d} (h : Cᵀ * C = A) (v z : Space d) :
    dot (C *ᵥ v) (C *ᵥ z) = dot v (A *ᵥ z) := by
  change (C *ᵥ v) ⬝ᵥ C *ᵥ z = v ⬝ᵥ A *ᵥ z
  rw [← h,← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec v,Matrix.vecMul_transpose]

private theorem cycle (A B : Mat d) (a : ℝ) :
    (A*B - a • (1:Mat d)).trace = (B*A - a • (1:Mat d)).trace ∧
    ((A*B - a • (1:Mat d))*(A*B - a • (1:Mat d))).trace =
      ((B*A - a • (1:Mat d))*(B*A - a • (1:Mat d))).trace := by
  have h : (A*B*(A*B)).trace = (B*A*(B*A)).trace := by
    rw [← mul_assoc,Matrix.trace_mul_comm _ B]
    simp only [mul_assoc]
  simp only [sub_mul,mul_sub,Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one,
    Matrix.trace_sub,Matrix.trace_smul,h,Matrix.trace_mul_comm A B,and_self]

/-- Weighted skew correction before estimating the diffusion form.
The argument factors the diffusion and cycles both traces. -/
theorem weighted_skew_trace (hd : 0 < d) (H A : Mat d) (hH : Hᵀ = H)
    (hA : A.PosDef) (v z : Space d) (r a : ℝ) :
    let p := A *ᵥ z
    let G := H * A + r • Matrix.vecMulVec v p - a • (1 : Mat d)
    G.trace ^ 2 / (d:ℝ) -
      r^2 * (dot v (A *ᵥ v) * dot z p - dot v p ^ 2) / 2 ≤ (G*G).trace := by
  obtain ⟨C,hC⟩ := factor hA
  let L := H + r • Matrix.vecMulVec v z
  let B := C * (L * Cᵀ) - a • (1 : Mat d)
  have hsym : Aᵀ = A := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hA.isHermitian.eq
  have hL : L * Cᵀ * C = H * A + r • Matrix.vecMulVec v (A *ᵥ z) := by
    have hza : z ᵥ* A = A *ᵥ z := (congrArg (fun M => z ᵥ* M) hsym).symm.trans
      (Matrix.vecMul_transpose A z)
    rw [mul_assoc,hC]
    unfold L
    rw [add_mul,Matrix.smul_mul,Matrix.vecMulVec_mul,hza]
  have hB : B = C * H * Cᵀ + r • Matrix.vecMulVec (C *ᵥ v) (C *ᵥ z) -
      a • (1 : Mat d) := by
    unfold B L
    rw [← mul_assoc,mul_add,add_mul,Matrix.mul_smul,Matrix.smul_mul,
      Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,Matrix.vecMul_transpose]
  have hT : (C * H * Cᵀ)ᵀ = C * H * Cᵀ := by
    rw [Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,hH,mul_assoc]
  have he (i j : Fin d) : B i j - B j i =
      r * ((C *ᵥ v) i * (C *ᵥ z) j - (C *ᵥ v) j * (C *ᵥ z) i) := by
    have ht : (C * H * Cᵀ) j i = (C * H * Cᵀ) i j :=
      congrArg (fun U : Mat d => U i j) hT
    simp only [hB,Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
      Matrix.vecMulVec_apply,ht,Matrix.one_apply,eq_comm (a := j) (b := i)]
    ring
  have hb := skew_trace hd B (C *ᵥ v) (C *ᵥ z) r he
  rw [areaSq,factor_pair hC,factor_pair hC,factor_pair hC] at hb
  obtain ⟨h₁,h₂⟩ := cycle (L*Cᵀ) C a
  rw [hL] at h₁ h₂
  dsimp only
  rw [h₁,h₂]
  exact hb

#print axioms skew_trace
#print axioms weighted_skew_trace
end
end Landau.Sharp
