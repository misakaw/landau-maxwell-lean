module
public import Sharp.TriEntropy28Weak
public import Sharp.TriPulse28Noise
public import Sharp.MovingFrame28
public import Landau.PreparedClosed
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

/-- A prescribed law for the averaged transverse eigenvalues. It is independent
of the initial label used in the tagged kernel. -/
def rounded (δ : ℝ) : Measure (Space 3) :=
  if δ = 0 then Moving.frame 0 else
    densityMeasure (mix (Moving.frame 0) (Real.sqrt (1-δ)) δ)

theorem frame_standard : Standard (Moving.frame (0:Fin 3)) := Beams.standard _

theorem rescaling (hd : δ ∈ Ioc (0:ℝ) (1/200)) :
    Rescaling (Real.sqrt (1-δ)) δ := by
  have hh : 0 < 1-δ := by linarith only [hd.2]
  exact ⟨Real.sqrt_pos.mpr hh,hd.1,by rw [Real.sq_sqrt hh.le,sub_add_cancel]⟩

theorem rounded_standard (hd : δ ∈ Icc (0:ℝ) (1/200)) : Standard (rounded δ) := by
  rw [rounded]
  split_ifs with h
  · exact frame_standard
  rw [frame_standard.measure_mix _ (lt_of_le_of_ne hd.1 (Ne.symm h))]
  exact frame_standard.mixed_standard _ (rescaling ⟨lt_of_le_of_ne hd.1 (Ne.symm h),hd.2⟩)

theorem rounded_coeff (hd : δ ∈ Icc (0:ℝ) (1/200)) (j : Fin 3) :
    diffusivity (rounded δ) j = (1-δ) * diffusivity (Moving.frame (0:Fin 3)) j + δ := by
  rw [rounded]
  split_ifs with h
  · simp [h]
  have hh : δ ∈ Ioc (0:ℝ) (1/200) := ⟨lt_of_le_of_ne hd.1 (Ne.symm h),hd.2⟩
  rw [frame_standard.coeff_mix (by decide) (rescaling hh),smoothedCoeff,
    Real.sq_sqrt (by linarith only [hd.2] : 0 ≤ 1-δ)]

theorem rounded_aligned (hd : δ ∈ Icc (0:ℝ) (1/200)) :
    TriPulse.Aligned (rounded δ) δ 0 := by
  intro i
  rw [rounded_coeff hd]
  fin_cases i
  · norm_num [Moving.base,TriPulse.shape]
  · rw [Moving.other (by decide)]
    norm_num [order,TriPulse.shape]
    ring
  · rw [Moving.other (by decide)]
    norm_num [order,TriPulse.shape]
    ring

theorem rounded_min (hd : δ ∈ Icc (0:ℝ) (1/200)) :
    MinDiffusion (rounded δ) (diffusivity (rounded δ) 0) := by
  have he : diffusivity (rounded δ) 0 = δ := by rw [rounded_coeff hd,Moving.base,mul_zero,zero_add]
  rw [he]
  refine ⟨hd.1,by linarith only [hd.2],?_⟩
  intro i
  rw [rounded_coeff hd]
  exact le_add_of_nonneg_left (mul_nonneg (by linarith only [hd.2])
    (frame_standard.diffusivity_nonneg (by decide) i))

#print axioms rounded_standard
#print axioms rounded_aligned
#print axioms rounded_min

end TriEntropy
end
end Landau.Sharp
