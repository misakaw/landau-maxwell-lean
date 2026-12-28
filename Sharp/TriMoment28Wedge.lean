module
public import Sharp.TriMoment28Word
public import Sharp.TriMoment28Cold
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
open Landau.Velocity (vdot)
variable {N : ℕ}

theorem uniform_add (f g : Pattern N → ℝ) :
    uniform (fun σ => f σ + g σ) = uniform f + uniform g := by
  simp only [uniform,Finset.sum_add_distrib,mul_add]

theorem uniform_const (N : ℕ) (a : ℝ) : uniform (fun _ : Pattern N => a) = a := by
  simp [uniform]

theorem uniform_scale (a : ℝ) (f : Pattern N → ℝ) :
    uniform (fun σ => a*f σ) = a*uniform f := by
  unfold uniform
  rw [← Finset.mul_sum,mul_left_comm]

theorem uniform_sub (f g : Pattern N → ℝ) :
    uniform (fun σ => f σ - g σ) = uniform f - uniform g := by
  simp only [uniform,Finset.sum_sub_distrib,mul_sub]

theorem uniform_div (a : ℝ) (f : Pattern N → ℝ) :
    uniform (fun σ => f σ / a) = uniform f / a := by
  unfold uniform
  rw [← Finset.sum_div,mul_div_assoc]

theorem uniform_mono {f g : Pattern N → ℝ} (h : ∀ σ, f σ ≤ g σ) :
    uniform f ≤ uniform g :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => h i)) (by positivity)

def lengthSq (v : TriGauss.Point) := v 0^2+v 1^2+v 2^2
def transverse (v : TriGauss.Point) := v 1^2+v 2^2
def pairing (v w : TriGauss.Point) := v 1*w 1+v 2*w 2

theorem length_as_square (v : TriGauss.Point) : lengthSq v = vdot v v := by
  simp [lengthSq,vdot,Fin.sum_univ_succ]
  ring

theorem transverse_eq (v : TriGauss.Point) :
    transverse v = lengthSq v - v 0^2 := by
  unfold transverse lengthSq
  ring

theorem length_nonneg (v : TriGauss.Point) : 0 ≤ lengthSq v := by
  unfold lengthSq
  positivity

theorem transverse_nonneg (v : TriGauss.Point) : 0 ≤ transverse v := by
  unfold transverse
  positivity

theorem transverse_le (v : TriGauss.Point) : transverse v ≤ lengthSq v := by
  rw [transverse_eq]
  exact sub_le_self _ (sq_nonneg _)

theorem length_linear (hq : q ∈ Icc (1/2:ℝ) 1) (hn : 0 < N) (i : ℕ)
    (σ : Pattern i) (v : TriGauss.Point) :
    lengthSq (linear q N i σ *ᵥ v) = Arc.clock q N i ^ 4 * lengthSq v := by
  rw [length_as_square,length_as_square]
  change (linear q N i σ *ᵥ v) ⬝ᵥ (linear q N i σ *ᵥ v) = Arc.clock q N i ^ 4 * (v ⬝ᵥ v)
  rw [Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose,Matrix.mulVec_mulVec,linear_unit hq hn,
    Matrix.smul_mulVec,Matrix.one_mulVec,smul_dotProduct,smul_eq_mul]

theorem length_cold (a : ℝ) (v : TriGauss.Point) :
    lengthSq (cold a *ᵥ v) = lengthSq v := by
  rw [length_as_square,length_as_square]
  change (cold a *ᵥ v) ⬝ᵥ (cold a *ᵥ v) = v ⬝ᵥ v
  rw [Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose,Matrix.mulVec_mulVec,cold_unit,Matrix.one_mulVec]

@[simp] theorem cold_hot (a : ℝ) (v : TriGauss.Point) : (cold a *ᵥ v) 0 = v 0 := by
  simp [cold,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]

theorem cold_transverse (a : ℝ) (v : TriGauss.Point) :
    transverse (cold a *ᵥ v) = transverse v := by
  rw [transverse_eq,transverse_eq,length_cold,cold_hot]

end Rotation

#print axioms Rotation.length_linear
#print axioms Rotation.cold_transverse

end
end Landau.Sharp.TriMoment
