module
public import Sharp.TriMoment28Mirror
public import Sharp.TriMoment28Chord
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
variable {b : Bool} {A B C D : TriGauss.Mat} {N : ℕ}

def Across (b : Bool) (A B : TriGauss.Mat) : Prop :=
  mirror b*A = B*mirror b

theorem Across.mul (ha : Across b A B) (hc : Across b C D) : Across b (A*C) (B*D) := by
  unfold Across at *
  rw [← Matrix.mul_assoc,ha,Matrix.mul_assoc,hc,← Matrix.mul_assoc]

theorem Across.add (ha : Across b A B) (hc : Across b C D) : Across b (A+C) (B+D) := by
  unfold Across at *
  rw [Matrix.mul_add,Matrix.add_mul,ha,hc]

theorem Across.sub (ha : Across b A B) (hc : Across b C D) : Across b (A-C) (B-D) := by
  unfold Across at *
  rw [Matrix.mul_sub,Matrix.sub_mul,ha,hc]

theorem Across.scale (ha : Across b A B) (s : ℝ) : Across b (s • A) (s • B) := by
  unfold Across at *
  rw [Matrix.smul_mul,Matrix.mul_smul,ha]

theorem Across.one (b : Bool) : Across b 1 1 := by simp [Across]

theorem Across.diag (b : Bool) (v : Fin 3 → ℝ) (hv : v 2 = v 1) :
    Across b (Matrix.diagonal v) (Matrix.diagonal v) := by
  unfold Across
  ext i j
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
  cases b <;> fin_cases i <;> fin_cases j <;> simp [mirror,hv]

theorem Across.linear (b : Bool) (q : ℝ) (N i : ℕ) (σ : Pattern i) :
    Across b (Rotation.linear q N i σ) (Rotation.linear q N i (reword b σ)) := by
  induction i with
  | zero => exact Across.one b
  | succ i ih =>
    have ht : Across b (applyLetter (σ 0) (Arc.lost q N i))
        (applyLetter (letterMap b (σ 0)) (Arc.lost q N i)) := mirror_damp _ _ _
    exact ht.mul (ih (fun j => σ j.succ))

theorem Across.residue (b : Bool) (q : ℝ) (N i : ℕ) (σ : Pattern i) :
    Across b (Rotation.residue q N i σ) (Rotation.residue q N i (reword b σ)) := by
  induction i with
  | zero => simp [Across,Rotation.residue]
  | succ i ih =>
    let h := Arc.lost q N i
    have ht : Across b (applyLetter (σ 0) h) (applyLetter (letterMap b (σ 0)) h) :=
      mirror_damp _ _ _
    have ht' : Across b (applyLetter (σ 0) h)ᵀ (applyLetter (letterMap b (σ 0)) h)ᵀ :=
      mirror_damp_t _ _ _
    have hs : Across b source source := mirror_source _
    exact ((ht.mul (ih (fun j => σ j.succ))).mul ht').add
      (hs.scale (forcing (Arc.clock q N i) h))

theorem Across.metric (b : Bool) (q : ℝ) (N : ℕ) (σ : Pattern N) :
    Across b (Rotation.metric q N σ) (Rotation.metric q N (reword b σ)) := by
  have hs := Across.diag b (factorAt (Estimates.width q)) rfl
  have hr := ((Across.one b).scale (Estimates.width q)).add (Across.residue b q N N σ)
  have hp := ((Across.one b).scale (Estimates.lower q+Estimates.upper q)).sub hr
  exact (hs.mul (hp.scale (Estimates.lower q*Estimates.upper q)⁻¹)).mul hs

end Rotation

#print axioms Rotation.Across.linear
#print axioms Rotation.Across.metric

end
end Landau.Sharp.TriMoment
