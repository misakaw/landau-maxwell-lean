module
public import Sharp.ShadowLaw29Mesh
public import Sharp.ShadowLaw29Local
public import Sharp.ShadowLaw29Noise
public import Sharp.Draw29Chain
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace ShadowLaw
variable {d : ℕ}

open Landau.Sharp.Dual Dual.SplitHeat Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open Landau.Velocity.Walk
open March (Grid)
open BeamModel (beta)
open Tangent (base side)
open scoped Matrix BigOperators
variable {q : ℕ} {k i j : Fin (q+1)} {n N : ℕ}
    {r s t b l h θ : ℝ} {x u z v : Space (q+1)}
open Landau.Sharp.Tangent (left proc localStep)
variable {g : Grid 1} {H : ℕ → Grid 1}
open Increment (drivers pack State)
variable (E : Experiment (q+1))

def outcome (k : Fin (q+1)) (b l : ℝ) (x : Space (q+1)) (w : Records (q+1)) :=
  unscale k (input k b x) x 1 (proc E k (2*l) (input k b x) 1 w)

def complete (k : Fin (q+1)) (b l : ℝ) (z x : Space (q+1)) (w : Records (q+1)) :=
  pack 1 (signal E k z 1 w) (outcome E k b l x w)

theorem preservation (k : Fin (q+1)) (b l : ℝ) (x : Space (q+1)) :
    MeasurePreserving (outcome E k b l x) E.P (observation k l (input k b x) x) :=
  (preserved k l _ _).comp (show MeasurePreserving (proc E k (2*l) (input k b x) 1)
    E.P (Moving.tangent k (2*l) (input k b x)) from
      ⟨Tangent.proc_meas E _ _ _ 1,Tangent.terminal_law E _ _ _⟩)

theorem left_succ (k : Fin (q+1)) (l : ℝ) (v : Space (q+1))
    (hi : N < g.size) (w : Records (q+1)) :
    left E k (2*l) v (times g) (N+1) w =
      left E k (2*l) v (times g) N w + physicalStep k l v (g.time N) (g.time (N+1))
        (proc E k (2*l) v (g.time N) w) (brownStep E.brown (g.time N) (g.time (N+1)) w) := by
  rw [Tangent.left_eq,Tangent.left_eq,Finset.sum_range_succ,times_at hi.le,
    times_at (show N+1 ≤ g.size from hi)]
  rfl

theorem at_node (he : E.ContinuousPaths) (hq : 0 < q) (k : Fin (q+1)) (b l : ℝ)
    (z x : Space (q+1)) (hx : x k = 0) (hi : N ≤ g.size) :
    ∀ᵐ w ∂E.P, Draw.chain k b l z x E.brown g N w =
      pack 1 (signal E k z (g.time N) w)
        (unscale k (input k b x) x (g.time N)
          (left E k (2*l) (input k b x) (times g) N w)) := by
  induction N with
  | zero =>
    filter_upwards [signal_zero E k z] with w hw
    simp only [Draw.chain,g.first,hw,Tangent.left_eq,Finset.range_zero,Finset.sum_empty,
      unscale_zero k _ hx]
  | succ i ih =>
    have hu : i < g.size := hi
    filter_upwards [ih hu.le,side_eq E he hq k (2*l) (input k b x) hu.le] with w hw hs
    rw [Draw.chain,Draw.advance,hw,driver_step,Increment.pack_step,one_mul,signal_step,
      left_succ E k l _ hu,scaled_step hq hs]

#print axioms preservation
#print axioms at_node

end ShadowLaw
end
end Landau.Sharp
