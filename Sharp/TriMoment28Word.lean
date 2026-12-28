module
public import Sharp.TriMoment28Step
public import Sharp.TriMoment28Grid
public import Sharp.TriMoment28Tree
@[expose] public section
namespace Landau.Sharp.TriMoment
noncomputable section
open Digits.Uni
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

open Set Filter Topology
variable {h q c : ℝ} {ι : Type}

namespace Rotation

open scoped Matrix
open TriGauss
open Arc (clock lost clock_start clock_end)

variable {N : ℕ}

def applyLetter (a : Choice) (h : ℝ) := damp a.1 h (signSine a.2 h)

def linear (q : ℝ) (N : ℕ) : (i : ℕ) → Pattern i → TriGauss.Mat
  | 0, _ => 1
  | i+1, σ => applyLetter (σ 0) (lost q N i) * linear q N i (fun j => σ j.succ)

def residue (q : ℝ) (N : ℕ) : (i : ℕ) → Pattern i → TriGauss.Mat
  | 0, _ => 0
  | i+1, σ =>
    let L := applyLetter (σ 0) (lost q N i)
    L * residue q N i (fun j => σ j.succ) * Lᵀ +
      forcing (clock q N i) (lost q N i) • source

theorem signed_square (b : Bool) (hh : h ∈ Icc (0:ℝ) 1) :
    signSine b h ^ 2 = h*factor h := by
  cases b <;> simp [signSine,sine_sq hh]

theorem letter_unit (a : Choice) (hh : h ∈ Icc (0:ℝ) 1) :
    (applyLetter a h)ᵀ * (applyLetter a h) = rho h^2 • (1 : TriGauss.Mat) :=
  damp_unit _ (signed_square _ hh)

theorem letter_right (a : Choice) (hh : h ∈ Icc (0:ℝ) 1) :
    applyLetter a h * (applyLetter a h)ᵀ = rho h^2 • (1 : TriGauss.Mat) :=
  damp_right _ (signed_square _ hh)

theorem vector_word (w : State) (q : ℝ) (N i : ℕ) (σ : Pattern i) :
    vec (track rule .column w q N i σ) = linear q N i σ *ᵥ vec w := by
  induction i with
  | zero => simp [track,linear]
  | succ i ih =>
    rw [track,vec_step,linear,ih,Matrix.mulVec_mulVec]
    rfl

theorem matrix_word (hq : q ∈ Icc (1/2:ℝ) 1) (hn : 0 < N)
    (m : Mode) (w : State) (hw : mat w = 0) (i : ℕ) (σ : Pattern i) :
    mat (track rule m w q N i σ) = residue q N i σ := by
  induction i with
  | zero => exact hw
  | succ i ih =>
    have hs := signed_square (σ 0).2 (lost_le hq hn i)
    unfold signSine at hs
    rw [track,mat_step _ _ _ _ _ hs,ih]
    rfl

theorem linear_unit (hq : q ∈ Icc (1/2:ℝ) 1) (hn : 0 < N)
    (i : ℕ) (σ : Pattern i) :
    (linear q N i σ)ᵀ * linear q N i σ = (clock q N i)^4 • (1 : TriGauss.Mat) := by
  induction i with
  | zero => simp [linear,clock_start hq hn]
  | succ i ih =>
    rw [linear,Matrix.transpose_mul,← Matrix.mul_assoc,Matrix.mul_assoc _ (_ᵀ) _,
      letter_unit _ (lost_le hq hn i),Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,ih,
      smul_smul,Arc.clock_step hq hn]
    congr 1
    unfold rho
    ring

theorem linear_right (hq : q ∈ Icc (1/2:ℝ) 1) (hn : 0 < N)
    (i : ℕ) (σ : Pattern i) :
    linear q N i σ * (linear q N i σ)ᵀ = (clock q N i)^4 • (1 : TriGauss.Mat) := by
  induction i with
  | zero => simp [linear,clock_start hq hn]
  | succ i ih =>
    rw [linear,Matrix.transpose_mul,← Matrix.mul_assoc,Matrix.mul_assoc _ (linear _ _ _ _) _,
      ih,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,letter_right _ (lost_le hq hn i),
      smul_smul,Arc.clock_step hq hn]
    congr 1
    unfold rho
    ring

end Rotation

#print axioms Rotation.vector_word
#print axioms Rotation.matrix_word
#print axioms Rotation.linear_unit

end
end Landau.Sharp.TriMoment
