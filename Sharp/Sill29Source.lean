module
public import Sharp.Sill29Frame
public import Sharp.SingleAxis29Transfer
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

theorem source_hh (w : Coefs) :
    source k w k k = w .hotHeat := by simp [Recursion.source,Hinge.diag,Hinge.split]

theorem source_hc (w : Coefs) (i : Fin q) :
    source k w k (k.succAbove i) = 0 := by
  simp [Recursion.source,Hinge.diag,Ne.symm (Fin.succAbove_ne k i)]

theorem source_ch (w : Coefs) (i : Fin q) :
    source k w (k.succAbove i) k = 0 := by
  simp [Recursion.source,Hinge.diag,Fin.succAbove_ne]

theorem source_cc (w : Coefs) (i j : Fin q) :
    source k w (k.succAbove i) (k.succAbove j) =
      w .coldHeat*diag i j := by
  simp [Recursion.source,Hinge.diag,Matrix.diagonal_apply,Hinge.split,
    (Fin.succAbove_right_injective (p:=k)).eq_iff,diag]

theorem block_trace (a : ℝ) (b : Fin q → ℝ) (C : Fin q → Fin q → ℝ) :
    coldTrace k (block k a b C) = tr C := by
  simp only [coldTrace,tr,block_cc]

#print axioms source_cc

end Sill
end
end Landau.Sharp
