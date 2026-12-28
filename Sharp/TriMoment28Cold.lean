module
public import Sharp.TriMoment28Interval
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
open scoped Matrix MatrixOrder

/-- Rotation in the plane of the two transverse temperatures. -/
def cold (a : ℝ) : TriGauss.Mat :=
  !![1,0,0; 0,Real.cos a,-Real.sin a; 0,Real.sin a,Real.cos a]

def splitCold : TriGauss.Mat := !![0,0,0; 0,-1,0; 0,0,1]

theorem cold_zero : cold 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cold]

theorem cold_flip (a : ℝ) : (cold a)ᵀ = cold (-a) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cold]

theorem cold_add (a b : ℝ) : cold (a+b) = cold a * cold b := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cold,Real.cos_add,Real.sin_add,Matrix.mul_apply,Fin.sum_univ_succ] <;> ring

theorem cold_unit (a : ℝ) : (cold a)ᵀ * cold a = 1 := by
  rw [cold_flip,← cold_add,neg_add_cancel,cold_zero]

theorem cold_right (a : ℝ) : cold a * (cold a)ᵀ = 1 := by
  rw [cold_flip,← cold_add,add_neg_cancel,cold_zero]

theorem cold_source (a : ℝ) : cold a * source * (cold a)ᵀ = source := by
  have he : cold a * source = source * cold a := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [cold,source,Matrix.mul_apply,Fin.sum_univ_succ] <;> ring
  rw [he,Matrix.mul_assoc,cold_right,Matrix.mul_one]

/-- Perturbation controlled relative to a covariance, including at singular endpoints. -/
def Caged (k : ℝ) (P R : TriGauss.Mat) := (-k) • P ≤ R ∧ R ≤ k • P

namespace Caged

variable {k : ℝ} {P R T W : TriGauss.Mat}

theorem zero (k : ℝ) : Caged k 0 0 := by simp [Caged]

theorem add (hp : Caged k P R) (ht : Caged k T W) : Caged k (P+T) (R+W) := by
  unfold Caged
  rw [smul_add,smul_add]
  exact ⟨add_le_add hp.1 ht.1,add_le_add hp.2 ht.2⟩

theorem transport (hp : Caged k P R) (A : TriGauss.Mat) :
    Caged k (A*P*Aᵀ) (A*R*Aᵀ) := by
  have hu := sandwich A hp.1
  have hv := sandwich A hp.2
  rw [Matrix.mul_smul,Matrix.smul_mul] at hu hv
  exact ⟨hu,hv⟩

theorem scale (hp : Caged k P R) (hc : c ∈ Icc (0:ℝ) 1) (hk : 0 ≤ k)
    (hP : 0 ≤ P) : Caged k P (c • R) := by
  have hd : 0 ≤ k • P := by simpa using scale_le hP hk
  have hu : c • (k • P) ≤ k • P := by
    have hw := scale_le hd (sub_nonneg.mpr hc.2)
    rw [smul_zero,sub_smul,one_smul] at hw
    exact sub_nonneg.mp hw
  refine ⟨?_,(scale_le hp.2 hc.1).trans hu⟩
  apply le_trans _ (scale_le hp.1 hc.1)
  rw [neg_smul,smul_neg]
  exact neg_le_neg hu

end Caged

end Rotation

#print axioms Rotation.cold_source
#print axioms Rotation.Caged.scale

end
end Landau.Sharp.TriMoment
