module
public import Sharp.Sill29Drift
public import Sharp.Sill29Noise
public import Sharp.Sill29Linear
public import Sharp.Sill29Derivative
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Sill
variable {d : ℕ}

open LatticeFlow (Bounded Coeff Motion Expansion Regular poly)
variable {q : ℕ} {i j u : Fin q} {a b c t : ℝ}
open SingleAxis (join join_hot join_cold block block_hh block_hc block_ch block_cc)
open Recursion (Index pack)
open Flex (Mat)
variable {k : Fin (q+1)} {x : State q}

open Hinge (Coefs)
open Intrinsic (entries variation)
open Vista (hotAt coldAt)
open Landau.Velocity.Walk
variable {p : ℝ → Frame} {d : ℝ → Data} {T δ ξ r l : ℝ} {w v : Coefs}

def restore (p : ℝ → Frame) (k : Fin (q+1)) (c : ℝ) (r : ℝ) :=
  (p r).piece k c 1

theorem local_fit [NeZero q] (h : Ties (d r) (p r)) (ha : Aligned w v (p r))
    (hm : Moves p r (q:ℝ)⁻¹ w v) (hw : SingleAxis.Clean q w v)
    (k : Fin (q+1)) (c a : ℝ) :
    SingleAxis.Fits (system q a d) (restore p k c) r k (c*a) w v := by
  refine ⟨fun x => (p r).piece k c 0 (wind (d r) x), (p r).move k w v,?_,?_,?_⟩
  · intro x i
    unfold restore
    simp_rw [fun u => h.noise k x u c a hw ha]
    exact Frame.expansion _ _ _ _ _ _ _ _
  · exact fun x i => hm.deriv k x c i
  intro x i
  exact congrFun (h.drift k x hw ha c (c*a)) i

theorem uniform (q : ℕ) (a : ℝ) (d : ℝ → Data) :
    (system q a d).weight = Recursion.uniform (Fin q) := by
  funext i
  simp [system,Recursion.uniform]

#print axioms local_fit

end Sill
end
end Landau.Sharp
