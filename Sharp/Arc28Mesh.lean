module
public import Sharp.Arc28Clock
public import Sharp.Arc28Convergence
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Arc

open Landau.Dynamics Landau.Velocity.Atom

variable {p q x y l u v z c : ℝ}


variable {N : ℕ}

def process (q : ℝ) (N : ℕ) : ℕ → Average
  | 0 => Average.start
  | i+1 => (process q N i).next (clock q N i) (lost q N i) (sine (lost q N i))

def atEnd (q : ℝ) (N : ℕ) := process q N N

theorem lost_le (hq : q ∈ Icc (1/2:ℝ) 1) (hN : 0 < N) (i : ℕ) :
    lost q N i ∈ Icc (0:ℝ) 1 := by
  have hl := lost_range hq hN i
  exact ⟨hl.1,hl.2.trans (mesh_le hN)⟩

theorem process_chain (hq : q ∈ Icc (1/2:ℝ) 1) (hN : 0 < N) :
    Chain N (process q N) (clock q N) := by
  refine ⟨hN,rfl,clock_start hq hN,?_⟩
  intro i _
  have hc := clock_range hq hN i
  exact ⟨⟨hc.1.le,hc.2⟩,_,lost_range hq hN i,_,sine_sq (lost_le hq hN i),clock_step hq hN i,rfl⟩

theorem convergence_end {Q : ℕ → ℝ} {N : ℕ → ℕ} (hn : Tendsto N atTop atTop)
    (hr : ∀ᶠ n in atTop, Q n ∈ Icc (1/2:ℝ) 1) (hq : Tendsto Q atTop (𝓝 q)) :
    Tendsto (fun n => (atEnd (Q n) (N n)).moments) atTop (𝓝 (solution q)) := by
  have hp : ∀ᶠ n in atTop, 0 < N n := hn.eventually (eventually_gt_atTop 0)
  apply convergence (Q:=fun n => clock (Q n) (N n)) (P:=fun n => process (Q n) (N n)) hn
  · filter_upwards [hr,hp] with i hi hp'
    exact process_chain hi hp'
  exact hq.congr' (hp.mono fun n hn => (clock_end _ hn).symm)

#print axioms convergence_end

end Arc

end
end Landau.Sharp
