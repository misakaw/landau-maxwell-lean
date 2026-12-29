module
public import Sharp.Sill29Source
public import Sharp.Sill29Hot
public import Sharp.Sill29Cold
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

open SingleAxis (Clean transfer transfer_hh transfer_hc transfer_ch transfer_cc coldTrace)
open Recursion (source)
variable [NeZero q] (k : Fin (q+1)) (x : State q)

theorem Ties.move_main (h : Ties d f) (w : Coefs) :
    transfer k f.B f.S f.B f.S (f.main k 1 x)+source k w =
      f.main k 0 (wind d x)+f.pull k w x := by
  ext i j
  rcases Fin.eq_self_or_eq_succAbove k i with hi|⟨p,hi⟩ <;> subst i <;>
    rcases Fin.eq_self_or_eq_succAbove k j with hj|⟨l,hj⟩ <;> subst j <;>
    simp only [Matrix.add_apply,transfer_hh,transfer_hc,transfer_ch,transfer_cc,
      source_hh,source_hc,source_ch,source_cc,Frame.main,Frame.pull,
      block_trace,block_hh,block_hc,block_ch,block_cc,Pi.zero_apply,add_zero]
  · exact h.drift_hh x w
  · exact h.drift_hc x l
  · rw [← h.drift_hc]
    ring
  exact h.drift_cc x w p l

theorem Ties.move_tangent (h : Ties d f) (v : Coefs) :
    transfer k f.u f.s f.B f.S (f.main k 1 x)+
      transfer k f.B f.S f.B f.S (f.tangent k 1 x)+
      transfer k f.B f.S f.u f.s (f.main k 1 x)+source k v =
      f.tangent k 0 (wind d x)+f.pull₁ k v x := by
  ext i j
  rcases Fin.eq_self_or_eq_succAbove k i with hi|⟨p,hi⟩ <;> subst i <;>
    rcases Fin.eq_self_or_eq_succAbove k j with hj|⟨l,hj⟩ <;> subst j <;>
    simp only [Matrix.add_apply,transfer_hh,transfer_hc,transfer_ch,transfer_cc,
      source_hh,source_hc,source_ch,source_cc,Frame.main,Frame.tangent,Frame.pull₁,
      block_trace,block_hh,block_hc,block_ch,block_cc,Pi.zero_apply,add_zero]
  · exact h.deriv_hh x v
  · exact h.deriv_hc x l
  · rw [← h.deriv_hc]
    ring
  exact h.deriv_cc x v p l

#print axioms Ties.move_tangent

end Sill
end
end Landau.Sharp
