module
public import Sharp.Quadrature29Rule
public import Sharp.Seed29Gaussian
public import Landau.Isotropic
public import Landau.Gap
public import Mathlib.Probability.Distributions.Gaussian.Real
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Quadrature
variable {d : ℕ}

open Landau.Sharp.Dual Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open March (Readout)
open Flex (Mat)
open scoped Matrix BigOperators
variable {n m : ℕ} {p q : Space d → ℝ} {U : Readout d}
    {x y : Space d} {k i j : Fin d}
open ProbabilityTheory
open scoped NNReal
variable {R : Rule d}

def law (d : ℕ) := Measure.pi (fun _ : Fin d => gaussianReal 0 1)

instance (d : ℕ) : IsProbabilityMeasure (law d) := by unfold law;infer_instance

def standard (d : ℕ) := Seed.gaussian (0 : Space d) (show (1 : Mat d).PosDef from Matrix.PosDef.one)

theorem standard_wick (d : ℕ) : Seed.Wick (standard d) 0 1 :=
  Seed.gaussian_wick _ _

theorem standard_density (d : ℕ) : Flex.normal (1 : Mat d) 0 = gauss 1 := by
  funext x
  have hv : vdot x x = r2 x := by simp [vdot,r2,sq]
  simp [Flex.normal,hv,gauss,r2]

theorem pdf (x : Space d) :
    gauss 1 x = ∏ i, gaussianPDFReal 0 1 (x i) := by
  simp only [gauss,r2,gaussianPDFReal_def,sub_zero,NNReal.coe_one,
    Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    ← Real.exp_sum,← Finset.sum_div,Finset.sum_neg_distrib]
  rw [show Real.pi*(2*1) = 2*Real.pi*1 by ring]

theorem scalar_pdf {s : Set ℝ} (hs : MeasurableSet s) :
    gaussianReal 0 1 s = ENNReal.ofReal (∫ y in s, gaussianPDFReal 0 1 y) := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,withDensity_apply _ hs,gaussianPDF_def]
  exact (ofReal_integral_eq_lintegral_ofReal (integrable_gaussianPDFReal 0 1).integrableOn
    (ae_of_all _ (gaussianPDFReal_nonneg _ _))).symm

theorem law_density (d : ℕ) :
    law d = densityMeasure (gauss 1) := by
  apply Measure.pi_eq
  intro s hs
  have hg : IntegrableOn (gauss 1) (univ.pi s) volume :=
    (integrable_gauss d zero_lt_one).integrableOn
  have hp : (∫ x in univ.pi s, gauss 1 x) = ∏ i, ∫ y in s i, gaussianPDFReal 0 1 y := by
    simp_rw [pdf]
    rw [volume_pi,Measure.restrict_pi_pi]
    exact integral_fintype_prod_eq_prod (fun _ => gaussianPDFReal 0 1)
  rw [densityMeasure,withDensity_apply _ (MeasurableSet.univ_pi hs),
    ← ofReal_integral_eq_lintegral_ofReal hg (ae_of_all _ fun x =>
      (gauss_pos x zero_lt_one).le),hp,ENNReal.ofReal_prod_of_nonneg]
  · exact Finset.prod_congr rfl fun i _ => (scalar_pdf (hs i)).symm
  exact fun i _ => integral_nonneg (gaussianPDFReal_nonneg _ _)

theorem integral_law (p : Space d → ℝ) :
    (∫ x, p x ∂law d) = (standard d).eval p := by
  rw [law_density,(gauss_density _ zero_lt_one).integral_formula,← standard_density]
  rfl

theorem integrable (hp : Poly n p) : Integrable p (law d) := by
  rw [law_density,(gauss_density _ zero_lt_one).integrable_iff,← standard_density]
  exact Seed.integrable_normal Matrix.PosDef.one _ hp

#print axioms integral_law
#print axioms integrable

end Quadrature
end
end Landau.Sharp
