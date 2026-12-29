module
public import Sharp.Flux29Supply
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Flux
variable {d : ℕ}

open Landau.Sharp.Dual Dual.SplitHeat Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open Landau.Velocity.Walk
open March (Readout Grid)
open Stage Roll
open Chord (driftWidth)
variable {μ : Measure (Space d)} {T r t h s m : ℝ}
  {x z : Space d} {k : Fin d} {i n : ℕ} {f : Space d → ℝ}

def increasing (g : Grid T) : Prop := ∀ i, i < g.size → 0 < g.dt i

def regular (ht : 0 ≤ T) (n : ℕ) : Grid T where
  size := n+1
  time i := (i:ℝ)*(T/((n:ℝ)+1))
  first := by simp
  last := by push_cast; field_simp
  asc := by
    intro i _
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast Nat.le_succ _

theorem regular_dt (ht : 0 ≤ T) (n i : ℕ) : (regular ht n).dt i = T/((n:ℝ)+1) := by
  unfold Grid.dt
  simp only [regular,Nat.cast_add,Nat.cast_one]
  ring

theorem regular_increasing (ht : 0 < T) (n : ℕ) : increasing (regular ht.le n) := by
  intro i _
  rw [regular_dt]
  positivity

theorem regular_fine (ht : 0 ≤ T) : March.Fine (regular ht) := by
  have hu : Tendsto (fun n : ℕ => T/((n:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  intro δ hδ
  filter_upwards [hu.eventually (Iio_mem_nhds hδ)] with n hn
  intro i _
  rwa [regular_dt]

#print axioms regular_fine

end Flux
end
end Landau.Sharp
