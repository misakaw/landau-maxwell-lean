module
public import Sharp.Seed29Gaussian
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Stage
variable {d : ℕ}

open Flex (Mat)
open scoped Matrix
variable {A B Q : Mat d} {Y u z : Space d} {i j k : Fin d} {s t : ℝ}
open Seed
open March (Readout)
open Landau.Sharp.Dual
variable {n : ℕ} {f : Space d → ℝ} {r c : ℝ}

def Ready (Q : Mat d) := Q = 0 ∨ Q.PosDef

def read (Y : Space d) (Q : Mat d) : Readout d := by
  classical
  exact if h : Q.PosDef then gaussian Y h else atom Y

theorem Ready.wick (h : Ready Q) (Y : Space d) : Wick (read Y Q) Y Q := by
  unfold read
  split
  · exact gaussian_wick _ _
  next hn =>
    rw [h.resolve_right hn]
    exact atom_wick _

theorem Ready.psd (h : Ready Q) : Q.PosSemidef := by
  rcases h with rfl|hp
  · exact Matrix.PosSemidef.zero
  exact hp.posSemidef

theorem Ready.dilate (h : Ready Q) (hc : 0 < c) : Ready (c • Q) := by
  rcases h with rfl|hp
  · exact Or.inl (smul_zero _)
  exact Or.inr (hp.smul hc)

theorem Ready.rotate (h : Ready Q) (ha : A*Aᵀ=1) : Ready (A*Q*Aᵀ) := by
  rcases h with rfl|hp
  · exact Or.inl (by simp)
  have hin : Function.Injective Aᵀ.mulVec := by
    intro u v he
    have hh := congrArg (fun x => A *ᵥ x) he
    simpa only [Matrix.mulVec_mulVec,ha,Matrix.one_mulVec] using hh
  right
  simpa using hp.conjTranspose_mul_mul_same hin

theorem Ready.inject (h : Ready Q) (hz : ∀ i, 0 < z i) (ht : 0 ≤ t) :
    Ready (Q + t • Matrix.diagonal z) := by
  rcases ht.eq_or_lt with ht|ht
  · rw [← ht,zero_smul,add_zero]; exact h
  exact Or.inr (Matrix.PosDef.posSemidef_add h.psd
    ((Matrix.PosDef.diagonal hz).smul ht))

theorem norm_y (Y : Space d) : Y ⬝ᵥ Y = r2 Y := by simp [r2,dotProduct,sq]

theorem norm_rotate (ha : Aᵀ*A=1) (Y : Space d) : r2 (A *ᵥ Y) = r2 Y := by
  rw [← norm_y,← norm_y,Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose,
    Matrix.mulVec_mulVec,ha,Matrix.one_mulVec]

theorem trace_rotate (ha : Aᵀ*A=1) (Q : Mat d) :
    Matrix.trace (A*Q*Aᵀ) = Matrix.trace Q := by
  rw [Matrix.trace_mul_cycle,ha,one_mul]

#print axioms Ready.wick
#print axioms Ready.rotate
#print axioms norm_rotate
#print axioms trace_rotate

end Stage
end
end Landau.Sharp
