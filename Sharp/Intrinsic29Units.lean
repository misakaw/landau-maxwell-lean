module
public import Sharp.Intrinsic29Normalize
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Intrinsic
variable {d : ℕ}

open Landau.Sharp.Dual Dual.SplitHeat Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open Landau.Velocity.Walk
open March (Grid)
open BeamModel (beta)
open Vista (clock damp cap normFactor chartUnit price Strip)
variable {T t r s u v ξ δ : ℝ} {i : ℕ} {g : Grid T}
open Arch (fraction time cutoff rewind gap clock_pos)
variable {G : ℕ → Grid T} {a : ℕ → ℝ} {h j θ : ℝ}
variable {l : ℝ}
def hotUnit (d : ℕ) (l ξ u : ℝ) :=
  Real.exp (-2*u)*Real.sqrt (baseVar d l ξ)*width d ξ

def coldUnit (d : ℕ) (l ξ u : ℝ) :=
  Real.exp (-(1+beta d)*u)*Real.sqrt (baseVar d l ξ)*Real.sqrt (width d ξ)

theorem hotUnit_sq (hd : 4 ≤ d) (hl : l ∈ Icc (0:ℝ) 1)
    (hξ : ξ ∈ Ico (0:ℝ) 1) (u : ℝ) :
    hotUnit d l ξ u ^ 2 =
    (Real.exp (4*u))⁻¹*baseVar d l ξ*width d ξ^2 := by
  rw [hotUnit,mul_pow,mul_pow,Real.sq_sqrt (baseVar_pos hd hl hξ).le,← Real.exp_neg]
  rw [sq (Real.exp _),← Real.exp_add]
  ring_nf

theorem coldUnit_sq (hd : 4 ≤ d) (hl : l ∈ Icc (0:ℝ) 1)
    (hξ : ξ ∈ Ico (0:ℝ) 1) (u : ℝ) :
    coldUnit d l ξ u ^ 2 =
    (Real.exp (2*(1+beta d)*u))⁻¹*baseVar d l ξ*width d ξ := by
  rw [coldUnit,mul_pow,mul_pow,Real.sq_sqrt (baseVar_pos hd hl hξ).le,
    Real.sq_sqrt (width_nonneg hd hξ),← Real.exp_neg]
  rw [sq (Real.exp _),← Real.exp_add]
  ring_nf

theorem unit_positive (hd : 4 ≤ d) (hl : l ∈ Icc (0:ℝ) 1)
    (hξ : ξ ∈ Ioo (0:ℝ) 1) (u : ℝ) :
    0 < hotUnit d l ξ u ∧ 0 < coldUnit d l ξ u := by
  have hp := width_pos hd hξ
  have hr := baseVar_pos hd hl (show ξ ∈ Ico (0:ℝ) 1 from ⟨hξ.1.le,hξ.2⟩)
  unfold hotUnit coldUnit
  constructor <;> positivity

theorem hot_end (hd : 4 ≤ d) (hξ : ξ ∈ Ioo (0:ℝ) 1) (l : ℝ) :
    hotUnit d l ξ (time ξ) = chartUnit d (l*ξ) (time ξ) := by
  rw [hotUnit,chartUnit,base_unit hd hξ,scale,sub_sub_cancel]
  rfl

theorem cold_end (hd : 4 ≤ d) (hl : l ∈ Icc (0:ℝ) 1) (hξ : ξ ∈ Ioo (0:ℝ) 1) :
    coldUnit d l ξ (time ξ) = Real.sqrt (cap d (l*ξ) (time ξ)) := by
  have hp := width_pos hd hξ
  have h₀ := (unit_positive hd hl hξ (time ξ)).2
  rw [← Real.sqrt_sq h₀.le,coldUnit_sq hd hl ⟨hξ.1.le,hξ.2⟩,baseVar_eq hd hξ]
  have he : damp (1+beta d) (time ξ) = (Real.exp (2*(1+beta d)*time ξ))⁻¹ := by
    rw [damp,← Real.exp_neg]
    congr 1
    ring
  rw [he]
  congr 1
  field_simp

#print axioms hot_end
#print axioms cold_end

end Intrinsic
end
end Landau.Sharp
