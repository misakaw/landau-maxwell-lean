module
public import Sharp.LatticeFlow29Terminal
public import Sharp.LimitCost29Finite
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace LatticeFlow
variable {d : ℕ}

open Loom (Row Slots atWord)
open Recursion (Index State)
open Moment (Tracks Computes Degree complete)
open Landau.Velocity Landau.Velocity.Atom Landau.Angular
open Landau.Dynamics Landau.Sharp.Dual Dual.SplitHeat
open Vista (hotAt coldAt)
open Landau.Velocity.Walk
open Roll (Sign)

variable {Ω ι σ ν : Type} [Fintype ι] [Fintype σ] {z : Space d} {k : Fin d}
  {T δ ξ : ℝ} {X : ℝ → Ω → State d} {Y : Motion Ω σ}
  {x : ι → Ω} {W : ℝ → ι → ℝ} {x₀ : Ω} {p : ν → Ω → ℝ}

open LimitCost (fourth meanCost covCost meanFormula covFormula)

theorem readout {P : Moment.Read (Index d)} {f : Moment.Test (Index d)}
    (hc : Computes ξ f P) (hd : Degree 4 P) (hX : ∀ y, X 1 y .one = 1) :
    P (complete (tensor x W X 4 1)) = avg x W 1 (fun y => f ξ (X 1 y)) := by
  let K : Moment.Integral (Index d) := fun q => avg x W 1 (fun y => q (X 1 y))
  let V : Moment.Series (Index d) := fun _ s => K (Moment.monomial s)
  have hk : Recursion.Linear K := by
    constructor
    · intro u v
      simp only [K,avg,Pi.add_apply,mul_add,Finset.sum_add_distrib]
    intro r v
    simp only [K,avg,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
  have hl : Tracks (fun _ => K) V := fun _ _ => tendsto_const_nhds
  have hu := hc.limit (fun _ => hk) hl (tendsto_const_nhds (x:=ξ))
  have he : P V = K (f ξ) := tendsto_nhds_unique hu tendsto_const_nhds
  refine Eq.trans (hd ?_) he
  intro n hn s
  exact Finset.sum_congr rfl fun i _ => congrArg (fun z => W 1 i*z)
    (Moment.pad_value (hX (x i)) hn s)

theorem Model.prices (h : Model k z T δ ξ p Y x₀ X)
    (l : Law (poly p 4) Y x₀ x W) (hd : 4 ≤ d) (hT : 0 < T)
    (hδ : δ ∈ Icc (0:ℝ) (scale T)) (hξ : ξ ∈ Ioo (0:ℝ) 1) (hy : ξ ≤ 1/10)
    (a b : ℝ) :
    meanFormula k T δ ξ a b (fourth k z T δ ξ) =
      avg x W 1 (fun y => meanCost k T δ a b ξ (X 1 y)) ∧
    covFormula k T δ ξ a b (fourth k z T δ ξ) =
      avg x W 1 (fun y => covCost k T δ a b ξ (X 1 y)) := by
  rw [fourth,← h.terminal l hd hT hδ hξ]
  exact ⟨readout (LimitCost.mean_computes hd hT hδ hξ hy k a b)
    ((LimitCost.deg_mean k T δ ξ a b).mono (by decide)) h.one,
    readout (LimitCost.cov_computes hd hT hδ hξ hy k a b)
      (LimitCost.deg_cov k T δ ξ a b) h.one⟩

#print axioms Model.prices

end LatticeFlow
end
end Landau.Sharp
