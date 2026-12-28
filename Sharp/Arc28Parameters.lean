module
public import Sharp.Arc28AllTerms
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


open AngleMix

structure Parameters (δ C : ℝ) (P B : Sym) (Y m V W : Point2) : Prop where
  pos : P.Pos
  det : δ ≤ P.det
  base : |P.a|+|P.b|+|P.c|+‖Y‖ ≤ C
  speed : |B.a|+|B.b|+|B.c|+‖m‖ ≤ C
  shift : ‖V‖+‖W‖ ≤ C

variable {n : ℕ} {P : ℝ → Fin n → Sym} {Y V : ℝ → Fin n → Point2}

theorem parameters (hp : ∀ i, (P x i).Pos) (hs : ∀ i, TensorSmooth x (fun r => P r i))
    (hy : ∀ i, ContDiffAt ℝ ∞ (fun r => Y r i) x)
    (hv : ∀ i, ContDiffAt ℝ ∞ (fun r => V r i) x) :
    ∃ δ C : ℝ, 0 < δ ∧ 1 ≤ C ∧ ∀ᶠ r in 𝓝 x, ∀ i,
      Parameters δ C (P r i) (tensorDot (fun t => P t i) r)
        (Y r i) (deriv (fun t => Y t i) r) (V r i) (deriv (fun t => V t i) r) := by
  obtain ⟨a,δ,A,ha,hd,hA,haa⟩ := local_uniform hp hs (fun i => (hy i).continuousAt)
  obtain ⟨b,B,hb,hB,hbb⟩ := local_derivative_bounds hs hy
  let f := fun r i => ‖V r i‖+‖deriv (fun t => V t i) r‖
  have hc (i : Fin n) : ContinuousAt (fun r => f r i) x :=
    (hv i).continuousAt.norm.add (continuous_dot (hv i)).norm
  obtain ⟨C,hC,hcc⟩ := local_finite_bound hc
  refine ⟨δ,A+B+C,hd,by linarith,?_⟩
  have he (r : ℝ) (hr : 0 < r) : ∀ᶠ t in 𝓝 x, t ∈ Icc (x-r) (x+r) :=
    Icc_mem_nhds (by linarith) (by linarith)
  filter_upwards [he _ ha,he _ hb,hcc] with r hra hrb hrc i
  exact ⟨(haa r hra i).1,(haa r hra i).2.1,
    (haa r hra i).2.2.trans (by linarith),(hbb r hrb i).trans (by linarith),
    (hrc i).trans (by linarith)⟩

variable {N : ℕ}

theorem path_parameters (ha : a ∈ Ioc (0:ℝ) (3/25)) (hx : x ∈ Ioc (0:ℝ) (3/25))
    (hy : y ∈ Icc (0:ℝ) (3/5)) (hn : 0 < N) (l u : ℝ) :
    ∃ δ C : ℝ, 0 < δ ∧ 1 ≤ C ∧ ∀ᶠ r in 𝓝 x, ∀ i,
      Parameters δ C (warpedP N y a r i) (pathShapeDot N y a r i)
        (pathMean N a l u r i) (pathMeanDot N a l u r i) (cross N a r i) (crossDot N a r i) := by
  have hh := path_smooth hy hn hx a l u
  exact parameters (P:=warpedP N y a) (Y:=pathMean N a l u) (V:=cross N a)
    (warp_proper ha hx hy hn).pos (fun i => (hh i).1)
    (fun i => (hh i).2.1) (fun i => (hh i).2.2)

#print axioms path_parameters

end Arc

end
end Landau.Sharp
