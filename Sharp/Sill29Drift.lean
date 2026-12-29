module
public import Sharp.Sill29Motion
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
variable (k : Fin (q+1)) (x : State q)

theorem join_zero : join k 0 0 = 0 := by
  funext i
  rcases Fin.eq_self_or_eq_succAbove k i with rfl|⟨j,rfl⟩
  · exact join_hot _ _ _
  · exact join_cold _ _ _ _

theorem Ties.drift [NeZero q] (h : Ties d f) (hw : Clean q w v) (ha : Aligned w v f)
    (c a : ℝ) :
    SingleAxis.drift k a w v (f.piece k c 1 x) =
      f.piece k c 0 (wind d x)+f.move k w v x := by
  have he : f.piece k c 1 x .one = 1 := rfl
  have hc : Recursion.cov (f.piece k c 1 x) = f.main k 1 x := rfl
  have hr : Recursion.rate (f.piece k c 1 x) = f.tangent k 1 x := rfl
  rw [hw.formula,he,hc,hr,ha.B,ha.S,ha.u,ha.s,one_smul,one_smul,
    h.move_main,h.move_tangent]
  rw [Frame.piece,Frame.move,Recursion.pack_add]
  have hF : (wind d x).F = 0 := rfl
  have hH : (wind d x).H = 0 := rfl
  have hG : (wind d x).G = 0 := rfl
  have hJ : (wind d x).J = 0 := rfl
  simp only [hF,hG,hJ,hH,Pi.zero_apply,mul_zero,add_zero]
  rw [show (fun _ : Fin q => (0:ℝ)) = 0 from rfl,join_zero]

#print axioms Ties.drift

end Sill
end
end Landau.Sharp
