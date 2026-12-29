module
public import Sharp.Sill29Ties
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

open SingleAxis (axis hot_vec cold_vec hot_right hot_left cold_left cold_right
  at_hot at_cold)
open Recursion (swing mean velocity cov)
open scoped Matrix
variable (k : Fin (q+1)) (x : State q) (u : Fin q) (c a : ℝ)

theorem Ties.cov (h : Ties d f) :
    Recursion.pair (swing k (axis k u) f.B f.S) (f.main k 1 x) =
      f.main k 0 (gust d a x u) := by
  ext i j
  rcases Fin.eq_self_or_eq_succAbove k i with hi|⟨p,hi⟩ <;> subst i <;>
    rcases Fin.eq_self_or_eq_succAbove k j with hj|⟨l,hj⟩ <;> subst j <;>
    simp only [Frame.main,Recursion.pair,Matrix.add_apply,hot_left,hot_right,
      cold_left,cold_right,block_hh,block_hc,block_ch,block_cc,at_cold]
  · simp only [Frame.top,Frame.side,gust,tr_edge]
    ring
  · rw [h.cross,f.base_symm 1 x u l]
    unfold diag
    ring
  · rw [h.cross]
    unfold diag
    ring
  simp only [Frame.base,Frame.side,gust,edge,diag]
  ring

theorem Ties.rate (h : Ties d f) :
    Recursion.pair (swing k (axis k u) f.u f.s) (f.main k 1 x)+
      Recursion.pair (swing k (axis k u) f.B f.S) (f.tangent k 1 x) =
        f.tangent k 0 (gust d a x u) := by
  ext i j
  rcases Fin.eq_self_or_eq_succAbove k i with hi|⟨p,hi⟩ <;> subst i <;>
    rcases Fin.eq_self_or_eq_succAbove k j with hj|⟨l,hj⟩ <;> subst j <;>
    simp only [Frame.main,Frame.tangent,Recursion.pair,Matrix.add_apply,hot_left,hot_right,
      cold_left,cold_right,block_hh,block_hc,block_ch,block_cc,at_cold]
  · simp only [Frame.top₁,Frame.side,Frame.side₁,gust,tr_edge]
    ring
  · rw [h.variation,f.base_symm 1 x u l,f.base₁_symm 1 x u l]
    unfold diag
    ring
  · rw [h.variation]
    unfold diag
    ring
  simp only [Frame.base₁,Frame.side,Frame.side₁,gust,edge,diag]
  ring

#print axioms Ties.rate

end Sill
end
end Landau.Sharp
