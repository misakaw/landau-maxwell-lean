module
public import Sharp.TriEntropy28Isometry
public import Sharp.TriEntropy28Side
public import Sharp.TriEntropy28Weights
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

variable {C : Fin n → TriGauss.Mat}

theorem lift_column (H : Fin n → ℝ) : liftHot H = column 0 H := by
  funext i j
  fin_cases j <;> simp [column,liftHot]

theorem cold_columns (H : Fin n → Point3) :
    coldOnly H = column 1 (fun i => H i 1) + column 2 (fun i => H i 2) := by
  funext i j
  fin_cases j <;> simp [coldOnly,column]

theorem Proper.cold_quadratic (h : Proper w C) (Y H : Fin n → Point3) (x : ℝ) :
    0 ≤ (∑ i, w i*coldNormSq (H i))*(x*x) +
      4*action w C Y (coldOnly H)*x + ∑ i, w i*coldTraceInv (C i) := by
  rw [cold_columns,h.action_add]
  simp only [cold_norm,transverse,coldTraceInv,mul_add,Finset.sum_add_distrib]
  have ha := h.direct_quadratic Y (fun i => H i 1) 1 x
  have hb := h.direct_quadratic Y (fun i => H i 2) 2 x
  change 0 ≤ _ + _ + ((∑ i, w i*(C i)⁻¹ 1 1)+(∑ i, w i*(C i)⁻¹ 2 2))
  linarith only [ha,hb]

theorem Proper.cold_bound (h : Proper w C) (Y H : Fin n → Point3) :
    (2*action w C Y (coldOnly H))^2 ≤
      (∑ i, w i*coldNormSq (H i))*(∑ i, w i*coldTraceInv (C i)) := by
  have hh := discrim_le_zero (h.cold_quadratic Y H)
  unfold discrim at hh
  linarith only [hh]

theorem avg_cold_nonneg (N : ℕ) (V : Draw N → Point3) :
    0 ≤ avg N (fun i => coldNormSq (V i)) :=
  Finset.sum_nonneg fun i _ => mul_nonneg (chance_nonneg N i)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem avg_square_nonneg (N : ℕ) (H : Draw N → ℝ) :
    0 ≤ avg N (fun i => (H i)^2) :=
  Finset.sum_nonneg fun i _ => mul_nonneg (chance_nonneg N i) (sq_nonneg _)

theorem Data.cold_weight (h : Data p v t s l η) (hu : u ∈ Ioc (0:ℝ) s)
    (hr : Ready (Rotation.root u) N)
    (Y H : ι → Draw N → Point3)
    {x : ℝ} (hx : ∑ i, p i * avg N (fun j => coldNormSq (H i j)) ≤ x) :
    (2*∑ i, p i * action (chance N) (commonCov (Rotation.root u) l N)
      (Y i) (coldOnly (H i)))^2 ≤ 44/25*x := by
  have hc := common_proper (h.interval hu) hr.pos h.factor
  have ht := common_trace hr h.window.low (h.bound_width hu)
  refine h.fixed_square (fun i => avg_cold_nonneg N (H i)) (by norm_num) (fun i => ?_) hx
  exact (hc.cold_bound (Y i) (H i)).trans ((mul_comm _ _).le.trans
    (mul_le_mul_of_nonneg_right ht (avg_cold_nonneg N (H i))))

theorem Data.hot_weight (h : Data p v t s l η) (hu : u ∈ Ioc (0:ℝ) s)
    (hr : Ready (Rotation.root u) N) (Y : ι → Draw N → Point3) (H : ι → Draw N → ℝ)
    {x : ℝ} (hx : ∑ i, p i * avg N (fun j => (H i j)^2) ≤ x) :
    (2*∑ i, p i * action (chance N) (commonCov (Rotation.root u) l N)
      (Y i) (liftHot (H i)))^2 ≤ 341/500*x := by
  have hc := common_proper (h.interval hu) hr.pos h.factor
  have ht : avg N (fun i => (commonCov (Rotation.root u) l N i)⁻¹ 0 0) ≤ 341/500 := by
    refine (avg_mono (g:=fun _ => 341/500) ?_).trans_eq (avg_value _ _)
    exact hr.axis_est h.window.low (by rw [width_id (h.interval hu)];exact (h.interval hu).2)
      (h.bound_width hu)
  refine h.fixed_square (fun i => avg_square_nonneg N (H i)) (by norm_num) (fun i => ?_) hx
  rw [lift_column]
  exact (hc.direct_bound (Y i) (H i) 0).trans ((mul_comm _ _).le.trans
    (mul_le_mul_of_nonneg_right ht (avg_square_nonneg N (H i))))

#print axioms Data.hot_weight
#print axioms Data.cold_weight

end TriEntropy
end
end Landau.Sharp
