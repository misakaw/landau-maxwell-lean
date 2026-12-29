module
public import Sharp.TriEntropy28Ratio
public import Sharp.TriMoment28Launch
public import Sharp.TriMoment28Blend
public import Sharp.TriSpeed28TreeCost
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
open scoped MatrixOrder
open TriMoment.Estimates (lower upper)
variable {q δ η : ℝ} {N : ℕ}

/-- Additive Gaussian covariance in the original coordinates. -/
def raw (q δ η : ℝ) (N : ℕ) (i : Draw N) :=
  physicalCov q δ η 1 N (plane N i) (coin N i)

def floorCov (q δ : ℝ) := (1-4*δ/3)*lower q

structure Admissible (q δ η : ℝ) : Prop where
  clock : q ∈ Ico (1/2:ℝ) 1
  deficit : δ ∈ Icc (0:ℝ) (1/200)
  split : |η| ≤ δ/2

namespace Admissible

theorem band (h : Admissible q δ η) : q ∈ Icc (1/2:ℝ) 1 :=
  ⟨h.clock.1,h.clock.2.le⟩

theorem floor_pos (h : Admissible q δ η) : 0 < floorCov q δ :=
  mul_pos (by linarith only [h.deficit.2]) (lower_pos h.clock)

theorem proper (h : Admissible q δ η) (hn : 0 < N) : Proper (chance N) (raw q δ η N) :=
  ⟨chance_nonneg N,chance_sum N,fun _ =>
    physical_pos h.clock hn h.deficit h.split (right_mem_Icc.mpr zero_le_one) _ _⟩

theorem lower_raw (h : Admissible q δ η) (hn : 0 < N) (i : Draw N) :
    floorCov q δ • (1 : TriGauss.Mat) ≤ raw q δ η N i := by
  have hc := caged_end h.band hn h.split (plane N i) (coin N i)
  have hr := base_range h.band hn (plane N i)
  have hl := blend_lower hc (base_pos h.clock hn _).posSemidef.nonneg (width_pos h.clock).le
    h.deficit.1 (right_mem_Icc.mpr zero_le_one)
  rw [floorCov,← smul_smul]
  exact (scale_le hr.1 (show 0 ≤ 1-4*δ/3 by linarith only [h.deficit.2])).trans hl

theorem inv_raw (h : Admissible q δ η) (hn : 0 < N) (i : Draw N) :
    (raw q δ η N i)⁻¹ ≤ (floorCov q δ)⁻¹ • (1 : TriGauss.Mat) := by
  have hu := inv_antitone _ _ (Matrix.PosDef.one.smul h.floor_pos)
    ((h.proper hn).spd i) (h.lower_raw hn i)
  refine hu.trans_eq ?_
  apply Matrix.inv_eq_left_inv
  rw [Matrix.smul_mul,Matrix.one_mul,smul_smul,inv_mul_cancel₀ h.floor_pos.ne',one_smul]

theorem half_le (h : Admissible q δ η) (hn : 0 < N) (i : Draw N) (X : Point3) :
    halfBill (raw q δ η N i) X ≤ (floorCov q δ)⁻¹ * lengthSq X / 2 := by
  have hx := quadratic_form_mono X _ _ (h.inv_raw hn i)
  rw [Matrix.smul_mulVec,Matrix.one_mulVec] at hx
  rw [halfBill,length_as_square]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  refine hx.trans_eq ?_
  change X ⬝ᵥ ((floorCov q δ)⁻¹ • X) = _
  rw [dotProduct_smul,smul_eq_mul]
  rfl

end Admissible

#print axioms Admissible.inv_raw
#print axioms Admissible.half_le

end TriEntropy
end
end Landau.Sharp
