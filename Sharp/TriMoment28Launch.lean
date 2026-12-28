module
public import Sharp.TriMoment28Sample
@[expose] public section
namespace Landau.Sharp.TriMoment
noncomputable section
open Digits.Uni
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

open Set Filter Topology
variable {h q c : ℝ} {ι : Type}

namespace Rotation
open scoped Matrix
variable {N : ℕ}

def Tag.launch (v : Tag) (s : ℝ) : TriGauss.Point :=
  v.a • initialVec 0 + Real.sqrt s • label v.p v.r

theorem Tag.launch_eq (v : Tag) (s : ℝ) :
    v.launch s = beam v.a (Real.sqrt s*v.p) (Real.sqrt s*v.r) := by
  rw [Tag.launch,beam_vec]
  congr 1
  funext i
  fin_cases i <;> simp [label]

theorem Tag.launch_perp (v : Tag) (s : ℝ) :
    transverse (v.launch s) = 2 * (Real.sqrt s)^2 * v.L := by
  rw [v.launch_eq]
  simp [transverse,beam,Tag.L]
  ring

theorem cold_initial (θ : ℝ) : cold θ *ᵥ initialVec 0 = initialVec 0 := by
  funext i
  fin_cases i <;> simp [cold,initialVec,vec,initial,startState,Matrix.mulVec,
    dotProduct,Fin.sum_univ_succ]

def physicalMean (q : ℝ) (N : ℕ) (X : TriGauss.Point) (F : Phase N) (i : Draw N) :=
  linear q N N (plane N i) *ᵥ (cold (F (coin N i)) *ᵥ X)

theorem physical_length (hq : q ∈ Icc (1/2:ℝ) 1) (hn : 0 < N)
    (X : TriGauss.Point) (F : Phase N) (i : Draw N) :
    lengthSq (physicalMean q N X F i) = q^4 * lengthSq X := by
  rw [physicalMean,length_linear hq hn,Arc.clock_end q hn,length_cold]

theorem vect_chart (q : ℝ) (v : Tag) (F : Phase N) (i : Draw N) :
    vect q v F i = scaleInv (Estimates.width q) *ᵥ
      physicalMean q N (Real.sqrt (Estimates.width q) • label v.p v.r) F i := by
  rw [vect,turned,ray_eval,← twist_eq,physicalMean,Matrix.mulVec_smul,
    Matrix.mulVec_smul,Matrix.mulVec_smul]
  rfl

theorem origin_chart (q : ℝ) (v : Tag) (F : Phase N) (i : Draw N) :
    origin q v F i = scaleInv (Estimates.width q) *ᵥ
      (physicalMean q N (v.launch (Estimates.width q)) F i - v.a • axial (q^4)) := by
  change v.a • axialMean q N (plane N i) + vect q v F i = _
  simp only [vect_chart,axialMean,hotMean,col,Tag.launch,physicalMean,Matrix.mulVec_add,
    Matrix.mulVec_smul,cold_initial,Matrix.mulVec_sub,smul_sub]
  abel

theorem label_scale (p r z : ℝ) :
    label (z*p) (z*r) = z • label p r := by
  funext i
  fin_cases i <;> simp [label]

theorem vect_dilate (q : ℝ) (v : Tag) (F : Phase N) (i : Draw N) (z : ℝ) :
    vect q (v.dilate z) F i = z • vect q v F i := by
  rw [vect_chart,vect_chart,Tag.dilate,label_scale,smul_comm _ z,physicalMean,physicalMean,
    Matrix.mulVec_smul,Matrix.mulVec_smul,Matrix.mulVec_smul]

theorem origin_dilate (q : ℝ) (v : Tag) (F : Phase N) (i : Draw N) (z : ℝ) :
    origin q (v.dilate z) F i = origin q v F i + (z-1) • vect q v F i := by
  change v.a • axialMean q N (plane N i) + vect q (v.dilate z) F i =
    v.a • axialMean q N (plane N i) + vect q v F i + _
  rw [vect_dilate,sub_smul,one_smul]
  abel

theorem sweep_cap (hq : q ∈ Icc (1/2:ℝ) 1) (v : Tag) (F : Phase N) (i : Draw N) :
    transverse (sweep q v F i) ≤ 2 * v.L := by
  have he : transverse (sweep q v F i) =
      (q^3)^2 * transverse (cold (F (coin N i)) *ᵥ label v.p v.r) := by
    simp only [transverse,sweep,Pi.smul_apply,smul_eq_mul]
    ring
  rw [he,cold_transverse]
  have ha : q^3 ≤ 1 := pow_le_one₀ (show 0 ≤ q by linarith only [hq.1]) hq.2
  have hb : (q^3)^2 ≤ 1 := pow_le_one₀ (show 0 ≤ q^3 by exact pow_nonneg (by linarith only [hq.1]) _) ha
  have hd := mul_le_mul_of_nonneg_right hb (transverse_nonneg (label v.p v.r))
  rw [one_mul] at hd
  exact hd.trans_eq (by simp [transverse,label,Tag.L];ring)

end Rotation

#print axioms Rotation.origin_chart
#print axioms Rotation.origin_dilate
#print axioms Rotation.sweep_cap

end
end Landau.Sharp.TriMoment
