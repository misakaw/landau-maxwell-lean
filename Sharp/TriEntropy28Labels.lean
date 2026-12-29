module
public import Sharp.TriEntropy28Weak
public import Sharp.TriPulse28Noise
public import Sharp.Pivot28FinitePaths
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

def identify (s : ℝ) (X : Space 3) : Tag :=
  ⟨X 0,X 1 / Real.sqrt s,X 2 / Real.sqrt s⟩

theorem launch_identify (hs : 0 < s) (X : Space 3) :
    (identify s X).launch s = X := by
  have hx := (Real.sqrt_pos.mpr hs).ne'
  rw [Tag.launch_eq]
  funext j
  fin_cases j <;> simp [identify,beam,mul_div_cancel₀ _ hx]

theorem cold_label (hs : 0 < s) (X : Space 3) :
    2*s*(identify s X).L = r2 (Shift.off 0 X) := by
  have hu := Tag.launch_perp (identify s X) s
  rw [launch_identify hs,Real.sq_sqrt hs.le,transverse_eq,length_r2] at hu
  rw [Shift.off_sq,hu]

theorem tag_mass (hA : Standard A.start) (hs : 0 < s) :
    ∑ i, A.p i * (identify s (A.z i)).L = diffusivity A.start 0 / s := by
  have hh := Shift.cloud_side (by decide : 2 ≤ 3) A hA 0
  simp_rw [← cold_label hs] at hh
  have hu : 2*s*(∑ i, A.p i * (identify s (A.z i)).L) =
      order 3 * diffusivity A.start 0 := by
    rw [← hh,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  norm_num [order] at hu
  rw [eq_div_iff hs.ne']
  linarith only [hu]

theorem tag_axis (A : Cloud ι 3) (s : ℝ) :
    ∑ i, A.p i * (identify s (A.z i)).axis = 1 - 2*diffusivity A.start 0/3 := by
  have hx : (∑ i, A.p i * (identify s (A.z i)).axis) = diagonal A.start 0 / 3 := by
    rw [A.diagonal_start,Finset.sum_div]
    exact Finset.sum_congr rfl fun _ _ => by rw [Tag.axis,identify]; dsimp; ring
  rw [hx,diffusivity,order]
  push_cast
  ring

/-- The two cold temperatures are δ ± 2η. The split may be maximal. -/
def asym (μ : Measure (Space 3)) := (diagonal μ 1 - diagonal μ 2)/4

theorem cold_sum (hμ : Standard μ) :
    diagonal μ 1 + diagonal μ 2 = 2*diffusivity μ 0 := by
  have hs := hμ.trace
  norm_num [Fin.sum_univ_succ] at hs
  norm_num [diffusivity,order]
  linarith

theorem asym_bound (hμ : Standard μ) :
    |asym μ| ≤ diffusivity μ 0 / 2 := by
  have hn (j : Fin 3) : 0 ≤ diagonal μ j :=
    integral_nonneg fun _ => mul_self_nonneg _
  rw [asym,abs_le]
  constructor <;> linarith only [hn 1,hn 2,cold_sum hμ]

theorem aligned (hμ : Standard μ) :
    TriPulse.Aligned μ (diffusivity μ 0) (asym μ) := by
  apply TriPulse.aligned_of_diagonal
  · norm_num [diffusivity,order]
    ring
  · unfold asym
    linarith only [cold_sum hμ]
  · unfold asym
    linarith only [cold_sum hμ]

#print axioms tag_mass
#print axioms tag_axis
#print axioms aligned
#print axioms asym_bound

end TriEntropy
end
end Landau.Sharp
