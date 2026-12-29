module
public import Sharp.Intrinsic29Entries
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
variable {l : ℝ}
variable {p : Args}
/-- Limits with no relative restriction on the two rates. -/
theorem zero_valid (hξ : ξ ∈ Ico (0:ℝ) 1) (hr : r ∈ Icc (0:ℝ) 1) :
    Valid ξ r (0^2) :=
  ⟨hξ,hr.1,sq_nonneg _,by simpa using hr.2⟩

variable {X R U : ℕ → ℝ}

theorem entries_limit (hd : 4 ≤ d) (hl : l ∈ Icc (0:ℝ) 1)
    (hξ : ξ ∈ Ico (0:ℝ) 1) (hr : r ∈ Icc (0:ℝ) 1)
    (hx : Tendsto X atTop (𝓝 ξ)) (hv : Tendsto R atTop (𝓝 r))
    (hu : Tendsto U atTop (𝓝 0)) :
    Tendsto (fun i => entries d l (X i) (R i) (U i)) atTop (𝓝 (entries d l ξ r 0)) := by
  apply tendsto_pi_nhds.mpr
  intro b
  exact step_limit (component_cont hd hl (p:=(ξ,r,0)) (zero_valid hξ hr) b) hx hv hu

theorem variation_limit (hd : 4 ≤ d) (hl : l ∈ Icc (0:ℝ) 1)
    (hξ : ξ ∈ Ioo (0:ℝ) 1) (hr : r ∈ Icc (0:ℝ) 1)
    (hx : Tendsto X atTop (𝓝 ξ)) (hv : Tendsto R atTop (𝓝 r))
    (hu : Tendsto U atTop (𝓝 0)) :
    Tendsto (fun i => variation d l (X i) (R i) (U i)) atTop (𝓝 (variation d l ξ r 0)) := by
  apply tendsto_pi_nhds.mpr
  intro b
  exact partial_limit (component_diff hd hl (p:=(ξ,r,0))
    (zero_valid ⟨hξ.1.le,hξ.2⟩ hr) hξ.1 b) hx hv hu

theorem entries_deriv (hd : 4 ≤ d) (hl : l ∈ Icc (0:ℝ) 1)
    (ha : Valid ξ r (θ^2)) (hp : 0 < ξ) (b : Term) :
    HasDerivAt (fun v => entries d l v r θ b) (variation d l ξ r θ b) ξ := by
  have he := component_diff hd hl (p:=(ξ,r,θ)) ha hp b
  exact (partial_deriv (he.differentiableAt one_ne_zero)).differentiableAt.hasDerivAt

def initial (d : ℕ) (l r : ℝ) : Term → ℝ
  | .width => 0
  | .hot => 1
  | .cold => 1
  | .bias => 0
  | .expand => 0
  | .project => 0
  | .hotHeat => 2*r+l/(1+beta d)
  | .coldHeat => 1

theorem entries_zero (hd : 4 ≤ d) (l : ℝ) (hr : r ∈ Icc (0:ℝ) 1) :
    entries d l 0 r 0 = initial d l r := by
  have h₀ : (0:ℝ) ∈ Ico (0:ℝ) 1 := ⟨le_rfl,zero_lt_one⟩
  funext b
  cases b <;> simp [entries,component,initial,outHot_at hd h₀ hr,outCold_at hd h₀ hr,
    bias_at,expand,project,turnCold,turnPlane,hotHeat_zero hd,coldHeat_zero hd]

theorem initial_limit (hd : 4 ≤ d) (hl : l ∈ Icc (0:ℝ) 1) (hr : r ∈ Icc (0:ℝ) 1)
    (hx : Tendsto X atTop (𝓝 0)) (hv : Tendsto R atTop (𝓝 r))
    (hu : Tendsto U atTop (𝓝 0)) :
    Tendsto (fun i => entries d l (X i) (R i) (U i)) atTop (𝓝 (initial d l r)) := by
  rw [← entries_zero hd _ hr]
  exact entries_limit hd hl ⟨le_rfl,zero_lt_one⟩ hr hx hv hu

#print axioms entries_deriv
#print axioms initial_limit
#print axioms variation_limit

end Intrinsic
end
end Landau.Sharp
