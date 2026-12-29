module
public import Sharp.TriEntropy28Fees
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

/-- An upper bound on the mean squared difference of the two discrete
angles. It requires no coupling estimate at the singular endpoint. -/
def discrepancy (t s u : ℝ) :=
  2*u^2*(t/s^2)+2*TriPulse.instant (Rotation.root u)

theorem Data.discrepancy_pos (h : Data p v t s l η) (hu : u ∈ Ioc (0:ℝ) s) :
    0 < discrepancy t s u := by
  have ht := h.window.time
  have hp := TriPulse.instant_pos (h.moving hu).clock
  unfold discrepancy
  positivity

theorem discrepancy_zero (t s : ℝ) :
    Tendsto (discrepancy t s) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have hp : Tendsto (fun a : ℝ => a) (𝓝[>] 0) (𝓝 0) :=
    Filter.tendsto_id.mono_left nhdsWithin_le_nhds
  have hq := tendsto_nhdsWithin_iff.mp TriPulse.root_tendsto |>.1
  simpa only [zero_pow (by decide : 2 ≠ 0),
    mul_zero,zero_mul,zero_add] using! (((hp.pow 2).const_mul 2).mul_const (t/s^2)).add
      (hq.const_mul 2)

theorem Data.joint_rate (h : Data p v t s l η) (hu : u ∈ Ioc (0:ℝ) s) (hn : 0 < N) :
    Arc.uniform (fun τ => (deltaAngle (Rotation.root u) s (Rotation.root s) u N τ)^2) ≤
      discrepancy t s u :=
  joint_variance (h.moving hu).band h.proper.band hn h.time.le s u

theorem Data.joint_turn_cost (h : Data p v t s l η) (hu : u ∈ Ioc (0:ℝ) s)
    (hr : Ready (Rotation.root u) N) (F : Rotation.Phase N) :
    ∑ i, p i * cost N (commonCov (Rotation.root u) l N)
      (angularStep (Rotation.root u) (v i) F
        (deltaAngle (Rotation.root u) s (Rotation.root s) u N)) 0 ≤
      17/10*(l*discrepancy t s u) := by
  refine (h.bound_sum (fun i => hr.joint_cost h.window.low (h.bound_width hu)
    (v i) F _ (h.discrepancy_pos hu).le (h.joint_rate hu hr.pos))).trans_eq ?_
  rw [← h.mass,Finset.sum_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem Data.joint_second (h : Data p v t s l η) (hu : u ∈ Ioc (0:ℝ) s)
    (hr : Ready (Rotation.root u) N) (F : Rotation.Phase N) :
    ∑ i, p i * avg N (fun j => (angularStep (Rotation.root u) (v i) F
        (deltaAngle (Rotation.root u) s (Rotation.root s) u N) j 0)^2) ≤
      l*discrepancy t s u := by
  refine (h.bound_sum (fun i => hr.angular_second (v i) F _
    (h.joint_rate hu hr.pos))).trans_eq ?_
  rw [← h.mass,Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem Data.angle_cost (h : Data p v t s l η) (hu : u ∈ Ioc (0:ℝ) s)
    (hr : Ready (Rotation.root u) N) (F : Rotation.Phase N) :
    ∑ i, p i * cost N (commonCov (Rotation.root u) l N)
      (vect (Rotation.root u) (v i).perp F) 0 ≤ 17/10*l :=
  (h.bound_sum fun i => hr.perp_cost h.window.low (h.bound_width hu) (v i) F).trans_eq
    (h.mixed_sum _)

#print axioms discrepancy_zero
#print axioms Data.joint_turn_cost
#print axioms Data.angle_cost

end TriEntropy
end
end Landau.Sharp
