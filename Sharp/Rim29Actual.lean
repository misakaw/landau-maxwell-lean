module
public import Sharp.Rim29Difference
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Rim
variable {d : ℕ}

open Landau.Sharp.Dual Dual.SplitHeat Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open Landau.Velocity.Walk
open March (Grid)
open Branch Stage Roll
open Flex (Mat)
open Trace29 (rotatedDiag rotatedFamily)
open scoped Matrix BigOperators
variable {μ : Measure (Space d)} {T r t h s : ℝ}
  {x z : Space d} {k : Fin d} {i n : ℕ} {A B : Mat d} {g : Grid T}
open Trace29 (pathHeatStep pathDriftStep physicalStepVariance rotatedPerturbation)
open BeamModel (beta)
variable {δ θ : ℝ} {a : Space d}
open Sway (Track)
open scoped MatrixOrder
variable {O : Fin g.size → Mat d}
open Vista (Strip travelTime loadAt mass rateCap spent price bill)
variable {m : Mesh d T} {v : ℝ} {ι : Type*} [Fintype ι] {J : Cloud ι d}
open Trace29 (standardColdDefect physicalCoefficient)

def actual (μ : Measure (Space d)) (k : Fin d) :=
  physicalCoefficient k (beta d) (diffusivity μ k) (standardColdDefect μ k)

theorem beta_id (hd : 2 ≤ d) : beta d*((d:ℝ)-1) = 1 := by
  unfold beta
  change 1/order d * order d = 1
  exact one_div_mul_cancel (order_pos hd).ne'

theorem actual_match (hd : 2 ≤ d) (μ : Measure (Space d)) (k : Fin d) :
    Match μ k (diffusivity μ k) (actual μ k) := by
  refine ⟨rfl, fun b hb => ?_⟩
  have hj := BeamModel.j_pos hd
  simp only [actual, physicalCoefficient, standardColdDefect, ite_eq_right hb]
  field_simp
  ring

theorem actual_constraints (hs : Standard μ) (hd : 4 ≤ d) (hδ : 0 ≤ diffusivity μ k) :
    Correction μ k (actual μ k) ∧ (∑ b, actual μ k b) = 0 ∧
      (∀ b, actual μ k b ≤ beta d*diffusivity μ k) := by
  have hd' : 2 ≤ d := by omega
  have hj := Rectangle.small hd
  obtain ⟨hk,hz,hsum⟩ := Trace29.standard_cold_defects hs hd' k
  obtain ⟨he,hm,hl⟩ := Trace29.physical_coefficients k (beta d) (diffusivity μ k)
    _ hd' (beta_id hd') hk hδ hz hsum
  have hb (b : Fin d) : actual μ k b ≤ beta d*diffusivity μ k := by
    by_cases h : b = k
    · subst b
      exact he.le.trans (mul_nonneg hj.1.le hδ)
    simp only [actual, physicalCoefficient, ite_eq_right h]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ (hz b)) hj.1.le
  refine ⟨⟨actual_match hd' μ k, ?_, hl, he⟩,hm,hb⟩
  intro b
  apply abs_le.mpr
  constructor
  · exact le_trans (by linarith only [mul_nonneg hj.1.le hδ]) (hl b)
  · exact (hb b).trans (mul_le_of_le_one_left hδ (by linarith only [hj.2]))

theorem square_mass (hd : 2 ≤ d) (hl : ∀ b, -(1-beta d)*δ ≤ a b)
    (hu : ∀ b, a b ≤ beta d*δ) (hm : (∑ b, a b) = 0) :
    (∑ b, a b^2) ≤ δ^2 := by
  have h (b : Fin d) : a b^2 ≤ (2*beta d-1)*δ*a b + beta d*(1-beta d)*δ^2 := by
    linarith only [mul_nonneg (sub_nonneg.mpr (hl b)) (sub_nonneg.mpr (hu b))]
  refine (Finset.sum_le_sum fun b _ => h b).trans ?_
  rw [Finset.sum_add_distrib,← Finset.mul_sum,hm,mul_zero,zero_add]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have he : (d : ℝ)*beta d = 1+beta d := by linarith only [beta_id hd]
  rw [← mul_assoc,← mul_assoc,he]
  linarith only [sq_nonneg (beta d*δ)]

#print axioms actual_constraints
#print axioms square_mass

end Rim
end
end Landau.Sharp
