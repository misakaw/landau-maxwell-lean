module
public import Sharp.TriEntropy28Physical
public import Sharp.TriEntropy28Moments
public import Sharp.TriEntropy28BV
public import Sharp.MovingStrong28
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
open TriMoment.Angular (angle)
open scoped MatrixOrder
open TriMoment.Estimates (upper)
open Landau.Velocity.Walk
variable {q δ η : ℝ} {N : ℕ}

def treeDensity (q δ η : ℝ) (N : ℕ) (X : Point3) :=
  law (chance N) (raw q δ η N) (physicalMean q N X (angle q N))

def treeMeasure (q δ η : ℝ) (N : ℕ) (X : Point3) :=
  densityMeasure (treeDensity q δ η N X)

def topCov (q δ : ℝ) := upper q + δ*Estimates.width q

theorem length_r2 (X : Point3) : lengthSq X = r2 X := by
  simp [lengthSq,r2,Fin.sum_univ_succ,add_assoc]

namespace Admissible

theorem raw_bv (h : Admissible q δ η) (hn : 0 < N) (X : Point3) :
    BVBound (treeDensity q δ η N X) (1+(floorCov q δ)⁻¹) := by
  apply (h.proper hn).bv
  intro i j
  have ht := (Matrix.le_iff.mp (h.inv_raw hn i)).diag_nonneg (i:=j)
  simpa only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply_eq,
    mul_one,sub_nonneg] using ht

theorem upper_raw (h : Admissible q δ η) (hn : 0 < N) (i : Draw N) :
    raw q δ η N i ≤ topCov q δ • (1 : TriGauss.Mat) := by
  have hc := caged_end h.band hn h.split (plane N i) (coin N i)
  have hu := blend_lim (s:=Estimates.width q) hc (base_pos h.clock hn _).posSemidef.nonneg
    h.deficit.1 (right_mem_Icc.mpr zero_le_one)
  rw [topCov,add_smul]
  exact hu.trans (add_le_add (base_range h.band hn _).2 le_rfl)

theorem trace_raw (h : Admissible q δ η) (hn : 0 < N) (i : Draw N) :
    Matrix.trace (raw q δ η N i) ≤ 3*topCov q δ := by
  have ht := (Matrix.le_iff.mp (h.upper_raw hn i)).trace_nonneg
  rw [Matrix.trace_sub,Matrix.trace_smul,Matrix.trace_one,smul_eq_mul] at ht
  norm_num at ht
  linarith only [ht]

theorem weight (h : Admissible q δ η) (hn : 0 < N) (X : Point3) :
    Integrable Walk.weight (treeMeasure q δ η N X) ∧
      (∫ x, Walk.weight x ∂treeMeasure q δ η N X) ≤ 1 + q^4*r2 X + 3*topCov q δ := by
  let Y := physicalMean q N X (angle q N)
  have hh := (h.proper hn).second_exact Y
  have hb (i : Draw N) : r2 (Y i) + Matrix.trace (raw q δ η N i) ≤
      q^4*r2 X + 3*topCov q δ := by
    rw [← length_r2,← length_r2 X,physical_length h.band hn]
    exact add_le_add le_rfl (h.trace_raw hn i)
  have hu := avg_mono hb
  rw [avg_value] at hu
  have hd := (h.raw_bv hn X).toDensity
  have hm : Mean volume 1 (treeDensity q δ η N X) :=
    ⟨hd.integrable,(h.proper hn).integral Y⟩
  have ht := hm.add hh
  have he : (fun x => treeDensity q δ η N X x * Walk.weight x) =
      fun x => treeDensity q δ η N X x + r2 x * law (chance N) (raw q δ η N) Y x := by
    funext x
    rw [Walk.weight,mul_add,mul_one,mul_comm _ (r2 x)]
    rfl
  rw [treeMeasure,hd.integrable_iff,hd.integral_formula,he]
  exact ⟨ht.integrable,ht.value.le.trans (by rw [add_assoc]; exact add_le_add le_rfl hu)⟩

end Admissible

#print axioms Admissible.raw_bv
#print axioms Admissible.weight

end TriEntropy
end
end Landau.Sharp
