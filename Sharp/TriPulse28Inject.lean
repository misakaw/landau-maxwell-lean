module
public import Sharp.TriPulse28Symbol
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped Matrix ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 4096

namespace TriPulse
open Landau.Velocity.Atom Landau.Dynamics

variable {h q δ η t θ : ℝ}

open TriMoment TriMoment.Rotation
open HighLaw28 (phase angularFrequency)

def injectionCov (δ η q h θ : ℝ) :=
  (1-rho h^2) • (1 : TriGauss.Mat) +
    (1-δ) • (forcing q h • Rotation.source) + distortion η (forcing q h) θ

def quad (B : TriGauss.Mat) (k : V) := phase k (B *ᵥ k)

theorem quad_one (k : V) : quad 1 k = r2 k := by
  rw [quad,Matrix.one_mulVec,phase_r2]

theorem quad_add (A B : TriGauss.Mat) (k : V) :
    quad (A+B) k = quad A k + quad B k := by
  rw [quad,Matrix.add_mulVec]
  exact dotProduct_add k _ _

theorem quad_scale (a : ℝ) (B : TriGauss.Mat) (k : V) :
    quad (a • B) k = a * quad B k := by
  rw [quad,Matrix.smul_mulVec]
  exact dotProduct_smul _ _ _

theorem quad_conj (A B : TriGauss.Mat) (k : V) :
    quad (A*B*Aᵀ) k = quad B (Aᵀ *ᵥ k) := by
  rw [quad,quad,transpose_phase,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,Matrix.mul_assoc]

theorem skew_forms (δ η : ℝ) (k : V) :
    skew δ η k = (1-δ) * quad Rotation.source k + η * quad splitCold k := by
  norm_num [skew,shape,quad,phase,Rotation.source,splitCold,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]
  ring

theorem quad_injection (δ η q h θ : ℝ) (k : V) :
    -quad (injectionCov δ η q h θ) k/2 = h * noise δ η q h (tilt θ k) := by
  have hx : quad Rotation.source (tilt θ k) = quad Rotation.source k := by
    rw [tilt,← quad_conj,cold_source]
  rw [noise_step,tilt_r2,skew_forms,hx,injectionCov,quad_add,quad_add,quad_scale,quad_one,
    quad_scale,quad_scale,distortion,quad_conj,quad_scale,tilt]
  ring

def atten (B : TriGauss.Mat) (k : V) : ℂ := (Real.exp (-quad B k/2) : ℂ)

theorem atten_update (δ η q h θ : ℝ) (k : V) (A B : TriGauss.Mat) :
    atten (A*B*Aᵀ+injectionCov δ η q h θ) k =
      (dampFactor δ η q h (tilt θ k):ℂ) * atten B (Aᵀ *ᵥ k) := by
  rw [atten,quad_add,quad_conj,neg_add,add_div,quad_injection,Real.exp_add,
    Complex.ofReal_mul,mul_comm]
  rfl

#print axioms quad_injection
#print axioms atten_update

end TriPulse
end
end Landau.Sharp
