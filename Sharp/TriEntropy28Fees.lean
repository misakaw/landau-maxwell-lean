module
public import Sharp.TriEntropy28Profile
public import Sharp.TriEntropy28Mixed
public import Sharp.TriEntropy28Price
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

theorem Data.constant_sum (h : Data p v t s l η) (x : ℝ) :
    ∑ i, p i * x = x := by rw [← Finset.sum_mul,h.tot,one_mul]

theorem Data.mixed_sum (h : Data p v t s l η) (x : ℝ) :
    ∑ i, p i * (x*(v i).L) = x*l := by
  rw [← h.mass,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem Data.axis_sum (h : Data p v t s l η) (x : ℝ) (hx : 0 ≤ x) :
    ∑ i, p i * (x*(v i).axis) ≤ x := by
  refine le_trans (b:=x*(∑ i, p i * (v i).axis)) ?_
    ((mul_le_mul_of_nonneg_left h.axis hx).trans_eq (mul_one _))
  rw [Finset.mul_sum]
  exact le_of_eq (Finset.sum_congr rfl fun _ _ => by ring)

theorem Data.bound_sum (h : Data p v t s l η) {f g : ι → ℝ} (he : ∀ i, f i ≤ g i) :
    ∑ i, p i * f i ≤ ∑ i, p i * g i :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (he i) (h.wt i)

theorem Data.run_rate (h : Data p v t s l η) (hn : 0 < N) :
    Arc.uniform (fun τ => (shiftRate s (Rotation.root s) N τ)^2) ≤ t/s^2 :=
  shift_variance h.proper.band hn h.time.le s

theorem Data.bound_width (h : Data p v t s l η) (hu : u ∈ Ioc (0:ℝ) s) :
    Estimates.width (Rotation.root u)*l ≤ 1/200 := by
  rw [width_id (h.interval hu)]
  exact (h.deficit (Ioc_subset_Icc_self hu)).2

theorem Data.one_sub (h : Data p v t s l η) (hu : u ∈ Ioc (0:ℝ) s) :
    0 < 1-Estimates.width (Rotation.root u)*l := by linarith only [h.bound_width hu]

theorem Data.axis_per_label (h : Data p v t s l η) (hu : u ∈ Ioc (0:ℝ) s)
    (hr : Ready (Rotation.root u) N) (z : Tag) (F : Rotation.Phase N) :
    cost N (commonCov (Rotation.root u) l N)
        (fast (Rotation.root u) z F (shiftRate s (Rotation.root s) N))
        (commonSlope (Rotation.root u) l N) ≤
      ((2/5)*z.axis + (59/100+(5/3)*(t/s^2))*z.L)/(1-u*l) + Pivot.halfMatrix l u := by
  have hh := hr.total_cost h.window.low (h.one_sub hu) z F _ (h.run_rate hr.pos)
  rw [width_id (h.interval hu)] at hh
  exact hh

theorem Data.axis_cost (h : Data p v t s l η) (hu : u ∈ Ioc (0:ℝ) s)
    (hr : Ready (Rotation.root u) N) (F : Rotation.Phase N) :
    ∑ i, p i * cost N (commonCov (Rotation.root u) l N)
        (fast (Rotation.root u) (v i) F (shiftRate s (Rotation.root s) N))
        (commonSlope (Rotation.root u) l N) ≤ Pivot.halfMean t s l u + Pivot.halfMatrix l u := by
  refine (h.bound_sum (fun i => h.axis_per_label hu hr (v i) F)).trans ?_
  simp only [mul_add,Finset.sum_add_distrib,← mul_div_assoc,← Finset.sum_div]
  rw [h.constant_sum]
  have ha := h.one_sub hu
  rw [width_id (h.interval hu)] at ha
  unfold Pivot.halfMean
  rw [h.mixed_sum]
  refine add_le_add (div_le_div_of_nonneg_right ?_ ha.le) le_rfl
  exact (add_le_add (h.axis_sum (2/5) (by norm_num)) le_rfl).trans_eq (by ring)

#print axioms Data.axis_cost

end TriEntropy
end
end Landau.Sharp
