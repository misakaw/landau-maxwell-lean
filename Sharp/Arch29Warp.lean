module
public import Sharp.Arch29Clock
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Arch
variable {d : ℕ}

open Landau.Sharp.Dual Dual.SplitHeat Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open Landau.Velocity.Walk
open March (Grid)
open BeamModel (beta)
open Vista (clock damp cap normFactor chartUnit price Strip)
variable {T t r s u v ξ δ : ℝ} {i : ℕ} {g : Grid T}

def warp (d : ℕ) (T ξ s : ℝ) :=
  rewind d (fraction d T s * clock (beta d) (time ξ))

theorem warp_gap (hd : 4 ≤ d) (hT : 0 < T) (hξ : ξ ∈ Ioo (0:ℝ) 1)
    (hs : s ∈ Icc 0 T) :
    0 < cutoff d (fraction d T s * clock (beta d) (time ξ)) := by
  have hu := mul_le_of_le_one_left (clock_pos hd (time_pos hξ)).le
    (fraction_mem hd hT hs).2
  have hh := mul_le_mul_of_nonneg_left hu (gap hd).le
  refine lt_of_lt_of_le ?_ (sub_le_sub_left hh 1)
  rw [← cutoff,cutoff_clock hd]
  exact Vista.damp_pos _ _

theorem warp_clock (hd : 4 ≤ d) (hT : 0 < T) (hξ : ξ ∈ Ioo (0:ℝ) 1)
    (hs : s ∈ Icc 0 T) :
    clock (beta d) (warp d T ξ s) = fraction d T s * clock (beta d) (time ξ) :=
  clock_rewind hd (warp_gap hd hT hξ hs)

theorem warp_first (d : ℕ) (T ξ : ℝ) : warp d T ξ 0 = 0 := by
  simp [warp,fraction,clock,damp,rewind,cutoff]

theorem warp_last (hd : 4 ≤ d) (hT : 0 < T) (ξ : ℝ) : warp d T ξ T = time ξ := by
  rw [warp,fraction,div_self (clock_pos hd hT).ne',one_mul,rewind_clock hd]

theorem warp_self (hd : 4 ≤ d) (hT : 0 < T) (s : ℝ) :
    warp d T (scale T) s = s := by
  rw [warp,time_scale,fraction,div_mul_cancel₀ _ (clock_pos hd hT).ne',rewind_clock hd]

theorem warp_increasing (hd : 4 ≤ d) (hT : 0 < T) (hξ : ξ ∈ Ioo (0:ℝ) 1) :
    StrictMonoOn (warp d T ξ) (Icc (0:ℝ) T) := by
  intro a ha b hb hab
  apply (clock_inc hd).lt_iff_lt.mp
  rw [warp_clock hd hT hξ ha,warp_clock hd hT hξ hb]
  exact mul_lt_mul_of_pos_right
    (div_lt_div_of_pos_right (clock_inc hd hab) (clock_pos hd hT))
    (clock_pos hd (time_pos hξ))

/-- Every step keeps the same fraction of the terminal intrinsic clock. -/
def warped (hd : 4 ≤ d) (hT : 0 < T) (hξ : ξ ∈ Ioo (0:ℝ) 1)
    (g : Grid T) : Grid (time ξ) where
  size := g.size
  time i := warp d T ξ (g.time i)
  first := by rw [g.first,warp_first]
  last := by rw [g.last,warp_last hd hT]
  asc i hi := (warp_increasing hd hT hξ).monotoneOn (g.mem hi.le)
    (g.mem hi) (g.asc i hi)

theorem warped_dt_pos (hd : 4 ≤ d) (hT : 0 < T) (hξ : ξ ∈ Ioo (0:ℝ) 1)
    (hi : i < g.size) (hh : 0 < g.dt i) : 0 < (warped hd hT hξ g).dt i :=
  sub_pos.mpr (warp_increasing hd hT hξ (g.mem hi.le) (g.mem hi) (sub_pos.mp hh))

#print axioms warp_self
#print axioms warped_dt_pos

end Arch
end
end Landau.Sharp
