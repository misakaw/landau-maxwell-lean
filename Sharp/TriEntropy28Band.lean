module
public import Sharp.TriEntropy28Cap
public import Sharp.TriEntropy28Inputs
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

variable {p : ι → ℝ} {v : ι → Tag} {u ε : ℝ}

open TriMoment.Angular (angle)
variable {N : ℕ} {z q Q : ℝ}

open scoped MatrixOrder
variable {a b c d : ℝ}

def box (a : ℝ) := 2*(a⁻¹)^2

structure Band (a u l : ℝ) : Prop where
  left : 0 < a
  edge : a ≤ u
  upper : u ≤ 77/1521
  frac : l ∈ Icc (0:ℝ) (1/4)
  small : u*l ≤ 1/200

namespace Band

theorem pos (h : Band a u l) : 0 < u := h.left.trans_le h.edge
theorem width (h : Band a u l) : u ∈ Ioc (0:ℝ) (77/1521) := ⟨h.pos,h.upper⟩
theorem one (h : Band a u l) : u ≤ 1 := by linarith only [h.upper]
theorem near (h : Band a u l) : Admissible (Rotation.root u) (u*l) 0 := by
  have hh := mul_nonneg h.pos.le h.frac.1
  exact ⟨(grid_root h.width).band,⟨hh,h.small⟩,by rw [abs_zero];positivity⟩

theorem factors (h : Band a u l) (j : Fin 3) :
    factorAt u j ∈ Icc a 1 := by
  by_cases hj : j = 0
  · rw [factorAt,ite_eq_left hj]
    exact ⟨h.edge,h.one⟩
  rw [factorAt,ite_eq_right hj]
  exact ⟨h.edge.trans (Real.le_sqrt_of_sq_le (by nlinarith only [h.one,h.pos])),
    Real.sqrt_le_iff.mpr ⟨by norm_num,by simpa using h.one⟩⟩

theorem inv_factor (h : Band a u l) (j : Fin 3) :
    |(factorAt u j)⁻¹| ≤ a⁻¹ := by
  rw [abs_of_pos (inv_pos.mpr (h.left.trans_le (h.factors j).1))]
  simpa only [one_div] using one_div_le_one_div_of_le h.left (h.factors j).1

theorem box_nonneg (a : ℝ) : 0 ≤ box a := by unfold box; positivity

theorem low_box (h : Band a u l) : (floorCov (Rotation.root u) (u*l))⁻¹ ≤ box a := by
  have ha := h.left
  have hf : a^2/2 ≤ floorCov (Rotation.root u) (u*l) := by
    rw [floorCov,Estimates.lower_eq,width_id h.width]
    have hp : 1/2 ≤ 1-4*(u*l)/3 := by linarith only [h.small]
    have hk : u^2 ≤ u^2*(1+(Rotation.root u)^4/2) := by
      linarith only [mul_nonneg (sq_nonneg u) (show 0 ≤ (Rotation.root u)^4 by positivity)]
    linarith only [mul_le_mul hp hk (sq_nonneg u) (by linarith only [hp] : 0 ≤ 1-4*(u*l)/3),
      sq_le_sq₀ ha.le h.pos.le |>.mpr h.edge]
  have he := one_div_le_one_div_of_le (by positivity) hf
  rw [one_div,one_div] at he
  exact he.trans_eq (by unfold box;ring)

theorem high_box (h : Band a u l) : topCov (Rotation.root u) (u*l) ≤ 2 := by
  rw [topCov,Estimates.upper,width_id h.width]
  have he := root_pow h.one
  linarith only [he,h.upper,sq_nonneg ((Rotation.root u)^6),
    mul_le_mul h.small h.one h.pos.le (by norm_num)]

theorem chart (h : Band a u l) (i : Draw N) :
    commonCov (Rotation.root u) l N i =
      rescale u (raw (Rotation.root u) (u*l) 0 N i) := by
  have hx := mixed_flat h.near.clock l 1 N
  rw [width_id h.width] at hx
  rw [← hx,mixedCov,Q3,width_id h.width]
  rfl

#print axioms low_box
#print axioms high_box
#print axioms chart
end Band

end TriEntropy
end
end Landau.Sharp
