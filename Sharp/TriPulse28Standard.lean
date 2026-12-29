module
public import Sharp.TriPulse28Jump
public import Sharp.ScoreLaw28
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

open ProbabilityTheory Landau.Velocity.Walk
open scoped ENNReal RealInnerProductSpace BoundedContinuousFunction

theorem standard_density (z : V) :
    gauss (d:=3) 1 z = ∏ i, gaussianPDFReal 0 1 (z i) := by
  rw [gauss,gaussianPDFReal_def]
  rw [show -r2 z / (2 * (1:ℝ)) = ∑ i, -((z i)^2) / 2 by
    simp [r2,Fin.sum_univ_succ]
    ring]
  rw [Real.exp_sum]
  simp only [mul_one]
  rw [show (Real.sqrt (Real.pi * (2:ℝ)))⁻¹ ^ 3 =
      ∏ _i : Fin 3, (Real.sqrt (2 * Real.pi))⁻¹ by
    simp [mul_comm]]
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  norm_num [mul_assoc,mul_left_comm,mul_comm]

theorem standard_transform (k : V) :
    (∫ z, (gauss (d:=3) 1 z:ℂ) * TriLaw.wave k z) =
      (Real.exp (-r2 k / 2) : ℂ) := by
  have he (z : V) : (gauss (d:=3) 1 z:ℂ) * TriLaw.wave k z =
      ∏ i, (gaussianPDFReal 0 1 (z i):ℂ) * Complex.exp ((k i * z i) * Complex.I) := by
    rw [standard_density,TriLaw.wave,HighLaw28.phase,Complex.ofReal_sum,
      Finset.mul_sum,Complex.exp_sum,Complex.ofReal_prod,← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun _ _ => by rw [Complex.ofReal_mul,mul_comm Complex.I]
  simp_rw [he]
  rw [integral_fintype_prod_volume_eq_prod (fun i : Fin 3 => fun x : ℝ =>
      (gaussianPDFReal 0 1 x:ℂ) * Complex.exp ((k i * x) * Complex.I))]
  simp_rw [ScoreLaw28.one_dim_gaussian_fourier_density]
  have hu := charFun_gaussian_product (v:=1) (by norm_num) k
  rw [show -r2 k / 2 = -1/2 * ∑ i, k i^2 by unfold r2;ring]
  simpa using hu

#print axioms standard_transform

end TriPulse
end
end Landau.Sharp
