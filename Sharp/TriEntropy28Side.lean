module
public import Sharp.TriEntropy28Fees
public import Sharp.TriEntropy28Motion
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

theorem avg_sq (N : ℕ) (f : Draw N → ℝ) :
    (avg N f)^2 ≤ avg N (fun i => (f i)^2) := by
  have hh := avg_mono (N:=N) (f:=fun i => (2*avg N f)*f i)
      (g:=fun i => (f i)^2 + (avg N f)^2)
      (fun i => by linarith only [sq_nonneg (f i-avg N f)])
  rw [avg_scale,avg_add,avg_value] at hh
  linarith only [hh]

theorem side_second (hr : Ready q N) (v : Tag) :
    avg N (fun i => coldNormSq (shifted q v (angle q N) i)) ≤ 8*(Estimates.width q*v.L) := by
  simp only [cold_norm]
  have hh := (avg_sq N (fun i => transverse (shifted q v (angle q N) i))).trans
    (hr.shifted_fourth v)
  apply le_of_sq_le_sq _ (mul_nonneg (by norm_num)
    (mul_nonneg (width_pos hr.clock).le v.L_nonneg))
  linarith only [hh,sq_nonneg (Estimates.width q*v.L)]

theorem Data.side_second_sum (h : Data p v t s l η) (hu : u ∈ Ioc (0:ℝ) s)
    (hr : Ready (Rotation.root u) N) :
    ∑ i, p i * avg N (fun j => coldNormSq
       (shifted (Rotation.root u) (v i) (angle (Rotation.root u) N) j)) ≤ 8*(u*l) := by
  refine (h.bound_sum (fun i => side_second hr (v i))).trans_eq ?_
  rw [width_id (h.interval hu),← h.mass,Finset.mul_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem Data.residual_sum (h : Data p v t s l η) (hr : Ready (Rotation.root s) N) :
    ∑ i, p i * avg N (fun j => coldNormSq
       (remainderVec (Rotation.root s) (v i) (angle (Rotation.root s) N) j)) ≤ s^2*l/2 := by
  simp only [cold_norm]
  refine (h.bound_sum (fun i => hr.remainder_second (v i) (angle (Rotation.root s) N))).trans_eq ?_
  rw [width_id h.left,← h.mass,Finset.mul_sum,Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem Data.direct_sum (h : Data p v t s l η) (hr : Ready q N) (F : Rotation.Phase N) :
    ∑ i, p i * avg N (fun j => (directValue q (v i) F j)^2) ≤ 89/1000*l :=
  (h.bound_sum (fun i => hr.direct_second (v i) F)).trans_eq (h.mixed_sum _)

#print axioms avg_sq
#print axioms Data.side_second_sum
#print axioms Data.residual_sum

end TriEntropy
end
end Landau.Sharp
