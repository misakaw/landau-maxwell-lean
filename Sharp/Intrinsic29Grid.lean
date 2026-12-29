module
public import Sharp.Arch29Warp
public import Sharp.March29Converge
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
theorem fraction_mono (hd : 4 ≤ d) (hT : 0 < T) :
    StrictMono (fraction d T) :=
  fun _ _ h => div_lt_div_of_pos_right (Arch.clock_inc hd h) (clock_pos hd hT)

theorem fraction_cont (d : ℕ) (T : ℝ) : Continuous (fraction d T) := by
  unfold fraction
  apply Continuous.div_const
  unfold clock damp
  fun_prop

/-- Normalized noise clock shared by all comparison parameters.
It depends on the fixed outer time T. -/
def grid (hd : 4 ≤ d) (hT : 0 < T) (g : Grid T) : Grid 1 where
  size := g.size
  time i := fraction d T (g.time i)
  first := by simp [g.first,fraction,clock,damp]
  last := by rw [g.last,fraction,div_self (clock_pos hd hT).ne']
  asc i hi := (fraction_mono hd hT).monotone (g.asc i hi)

theorem dt_pos (hd : 4 ≤ d) (hT : 0 < T) (hg : 0 < g.dt i) :
    0 < (grid hd hT g).dt i :=
  sub_pos.mpr (fraction_mono hd hT (sub_pos.mp hg))

theorem fine (hd : 4 ≤ d) (hT : 0 < T) (hg : March.Fine G) :
    March.Fine (fun n => grid hd hT (G n)) := by
  intro ε he
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous
      ((fraction_cont d T).continuousOn (s:=Icc 0 T))) ε he
  filter_upwards [hg δ hδ] with n hn
  intro i hi
  have hh := hu _ ((G n).mem hi) _ ((G n).mem (Nat.le_of_lt hi))
    (by rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr ((G n).asc i hi))]; exact hn i hi)
  rw [Real.dist_eq] at hh
  exact lt_of_le_of_lt (le_abs_self _) hh

def width (d : ℕ) (ξ : ℝ) := clock (beta d) (time ξ)
def instant (d : ℕ) (ξ r : ℝ) := rewind d (r*width d ξ)
def lapse (d : ℕ) (ξ r h : ℝ) := instant d ξ (r+h)-instant d ξ r

theorem width_pos (hd : 4 ≤ d) (hξ : ξ ∈ Ioo (0:ℝ) 1) : 0 < width d ξ :=
  clock_pos hd (Arch.time_pos hξ)

theorem instant_phys (hd : 4 ≤ d) (hT : 0 < T) (s : ℝ) :
    instant d (scale T) (fraction d T s) = s := Arch.warp_self hd hT _

theorem lapse_eq (hd : 4 ≤ d) (hT : 0 < T) (ξ : ℝ) (g : Grid T) (i : ℕ) :
    lapse d ξ ((grid hd hT g).time i) ((grid hd hT g).dt i) =
      Arch.warp d T ξ (g.time (i+1))-Arch.warp d T ξ (g.time i) := by
  rw [lapse,(grid hd hT g).shift]
  rfl

theorem lapse_phys (hd : 4 ≤ d) (hT : 0 < T) (g : Grid T) (i : ℕ) :
    lapse d (scale T) ((grid hd hT g).time i) ((grid hd hT g).dt i) = g.dt i := by
  rw [lapse_eq,Arch.warp_self hd hT,Arch.warp_self hd hT]
  rfl

#print axioms fine
#print axioms lapse_phys

end Intrinsic
end
end Landau.Sharp
