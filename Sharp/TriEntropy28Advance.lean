module
public import Sharp.TriEntropy28Running
public import Sharp.TriEntropy28Feedback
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

theorem action_rate (hc : Proper (chance N) (commonCov q l N))
    (w : Tag) (F D : Rotation.Phase N) :
    action (chance N) (commonCov q l N) (origin q w F) (testRate q w F D) =
      straight q l w F-hotAction q l w F/2+spinning q l w F D := by
  rw [split_rate,hc.action_add,hc.action_sub,hc.action_scale]
  unfold straight hotAction spinning
  ring

theorem running_deriv (hd : Differential) (hu : u ∈ Ioo (0:ℝ) (77/1521))
    (hn : 0 < N) (hl : l ∈ Icc (0:ℝ) (1/4)) (s Q : ℝ) (w : Tag) :
    let q := Rotation.root u
    let F := advancing s Q N u
    HasDerivAt (fun r => hotAction (Rotation.root r) l w (advancing s Q N r))
      (straight q l w F - hotAction q l w F/2 +
       (spinVar Q N*u/s^2)*(axialBias q l w F-hotAction q l w F) +
       axialFeedback q l w F (shiftRate s Q N) + axialError q s Q l u N w) u := by
  have hc := common_proper (Ioo_subset_Ioc_self hu) hn hl
  have ho : ∀ᶠ r in 𝓝 u, r ∈ Ioo (0:ℝ) (77/1521) := Ioo_mem_nhds hu.1 hu.2
  have hh := @hd _ _ _ _ _ _ _ _ _ u (ho.mono fun r hr =>
    running (U:=advancing s Q N) (Ioo_subset_Ioc_self hr) hn hl (speed_advancing s Q r N) w)
  apply hh.congr_deriv
  dsimp only [axialError,axialFeedback]
  rw [action_rate hc]
  ring

theorem Data.axial_deriv (hd : Differential) (h : Data p v t s l η) (hs : s < 77/1521)
    (hu : u ∈ Ioc (0:ℝ) s) (hn : 0 < N) :
    let q := Rotation.root u
    let Q := Rotation.root s
    let F := advancing s Q N u
    HasDerivAt (axial p v s l N)
      ((∑ i, p i * straight q l (v i) F) - axial p v s l N u/2 +
       (spinVar Q N*u/s^2)*((∑ i, p i * axialBias q l (v i) F)-axial p v s l N u) +
       (∑ i, p i * axialFeedback q l (v i) F (shiftRate s Q N)) +
       (∑ i, p i * axialError q s Q l u N (v i))) u := by
  have hh := HasDerivAt.fun_sum (u:=Finset.univ) fun i _ =>
    (running_deriv hd (u:=u) ⟨hu.1,hu.2.trans_lt hs⟩ hn h.factor s (Rotation.root s) (v i)).const_mul (p i)
  apply hh.congr_deriv
  simp only [axial,Finset.sum_div,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

#print axioms running_deriv
#print axioms Data.axial_deriv

end TriEntropy
end
end Landau.Sharp
