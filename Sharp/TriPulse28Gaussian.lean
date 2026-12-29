module
public import Sharp.TriPulse28Standard
public import Sharp.TriPulse28Inject
public import Sharp.TriGauss28Normalize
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

open TriGauss
open scoped ENNReal MatrixOrder

variable {P : TriGauss.Mat}

theorem sqrt_change (hp : P.PosDef) (F : V → ℂ) (hf : Continuous F) :
    (∫ z : V, F (CFC.sqrt P *ᵥ z)) =
       ((Real.sqrt P.det)⁻¹:ℝ) * (∫ x, F x) := by
  let S := CFC.sqrt P
  have hd : S.det = Real.sqrt P.det := (covarianceSqrt_data P hp).2.2
  have hd' : 0 < S.det := hd.symm ▸ Real.sqrt_pos.2 hp.det_pos
  have he : Measure.map S.mulVecLin (volume : Measure V) =
      ENNReal.ofReal (S.det⁻¹) • volume := by
    simpa [abs_of_pos hd'] using Real.map_matrix_volume_pi_eq_smul_volume_pi hd'.ne'
  change (∫ z, F (S.mulVecLin z)) = _
  rw [← integral_map (by fun_prop) hf.aestronglyMeasurable,he,integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.mpr hd'.le),RCLike.real_smul_eq_coe_mul,hd]
  rfl

theorem sqrt_energy (hp : P.PosDef) (k : V) :
    r2 ((CFC.sqrt P)ᵀ *ᵥ k) = quad P k := by
  obtain ⟨hs,hj,_⟩ := covarianceSqrt_data P hp
  rw [← phase_r2,transpose_phase,Matrix.mulVec_mulVec,hj.isSymm.eq,← pow_two,hs]
  rfl

theorem centered_transform (hp : P.PosDef) (k : V) :
    (∫ x, (normal P 0 x:ℂ) * TriLaw.wave k x) = atten P k := by
  have hx := sqrt_change hp (fun x => (normal P 0 x:ℂ)*TriLaw.wave k x)
    ((Complex.continuous_ofReal.comp (normal_smooth P 0).continuous).mul
      (TriLaw.wave_continuous k))
  have hh : ((↑((Real.sqrt P.det)⁻¹:ℝ)):ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_pos.mpr hp.det_pos).ne')
  apply mul_left_cancel₀ hh
  rw [← hx]
  have hf (z : V) : (normal P 0 (CFC.sqrt P *ᵥ z):ℂ) *
      TriLaw.wave k (CFC.sqrt P *ᵥ z) =
      (↑((Real.sqrt P.det)⁻¹:ℝ):ℂ) *
        ((gauss (d:=3) 1 z:ℂ) * TriLaw.wave ((CFC.sqrt P)ᵀ *ᵥ k) z) := by
    rw [normal_sqrt_pullback hp,TriLaw.wave,TriLaw.wave,transpose_phase,
      Complex.ofReal_div,Complex.ofReal_inv]
    ring
  simp_rw [hf]
  rw [integral_const_mul,standard_transform,sqrt_energy hp]
  rfl

theorem normal_transform (hp : P.PosDef) (k Y : V) :
    (∫ x, (normal P Y x:ℂ) * TriLaw.wave k x) = atten P k * TriLaw.wave k Y := by
  rw [← integral_add_right_eq_self (fun x => (normal P Y x:ℂ)*TriLaw.wave k x) Y]
  have he (x : V) : TriLaw.wave k (x+Y) = TriLaw.wave k x * TriLaw.wave k Y := by
    have hh : phase k (x+Y) = phase k x + phase k Y := dotProduct_add k x Y
    rw [TriLaw.wave,hh]
    exact Pulse.wave_add _ _
  have hn (x : V) : normal P Y (x + Y) = normal P 0 x := by simp [normal]
  simp_rw [hn,he,← mul_assoc]
  rw [integral_mul_const,centered_transform hp]

#print axioms normal_transform

end TriPulse
end
end Landau.Sharp
