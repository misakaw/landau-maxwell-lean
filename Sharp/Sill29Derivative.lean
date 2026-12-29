module
public import Sharp.Sill29Time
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
variable {d : Data} {f : Frame} {w v : Coefs}

variable {p : ℝ → Frame} {r y : ℝ}

theorem Moves.deriv (h : Moves p r (q:ℝ)⁻¹ w v) (k : Fin (q+1))
    (x : State q) (c : ℝ) (z : Index (q+1)) :
    HasDerivAt (fun t => (p t).piece k c 1 x z) ((p r).move k w v x z) r := by
  cases z with
  | one | signal => exact hasDerivAt_const _ _
  | pos i => exact hasDerivAt_const _ _
  | vel i =>
    rcases Fin.eq_self_or_eq_succAbove k i with hi|⟨u,hi⟩ <;> subst i <;>
      simp only [Frame.move,Frame.piece,pack,join_hot,join_cold,Pi.zero_apply] <;>
      exact h.speed _ _
  | cov i j =>
    rcases Fin.eq_self_or_eq_succAbove k i with hi|⟨u,hi⟩ <;> subst i <;>
      rcases Fin.eq_self_or_eq_succAbove k j with hj|⟨l,hj⟩ <;> subst j <;>
      simp only [Frame.move,Frame.piece,pack,Frame.main,Frame.pull,
        block_hh,block_hc,block_ch,block_cc,Pi.zero_apply]
    · exact h.top _
    · exact h.side _ _
    · exact h.side _ _
    · exact h.base _ _ _
  | rate i j =>
    rcases Fin.eq_self_or_eq_succAbove k i with hi|⟨u,hi⟩ <;> subst i <;>
      rcases Fin.eq_self_or_eq_succAbove k j with hj|⟨l,hj⟩ <;> subst j <;>
      simp only [Frame.move,Frame.piece,pack,Frame.tangent,Frame.pull₁,
        block_hh,block_hc,block_ch,block_cc,Pi.zero_apply]
    · exact h.top₁ _
    · exact h.side₁ _ _
    · exact h.side₁ _ _
    · exact h.base₁ _ _ _

#print axioms Moves.deriv

end Sill
end
end Landau.Sharp
