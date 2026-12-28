module
public import Sharp.TriMoment28Spin
public import Sharp.TriMoment28Increment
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

open Arc (clock lost clock_range clock_start clock_end)
open TriMoment.Angular (jumps)
open scoped Matrix MatrixOrder

variable {δ η θ : ℝ} {N : ℕ}

def atCov (q : ℝ) (N i : ℕ) (σ : Pattern i) :=
  Estimates.width (clock q N i) • (1 : TriGauss.Mat) + residue q N i σ

def offAxis (η q : ℝ) (N : ℕ) :
    (i : ℕ) → Pattern i → BoolPattern i → ℝ → TriGauss.Mat
  | 0, _, _, _ => 0
  | i+1, σ, τ, θ =>
    let L := applyLetter (σ 0) (lost q N i)
    let a := if τ 0 then jumps q N i else -jumps q N i
    let V := offAxis η q N i (fun j => σ j.succ) (fun j => τ j.succ) (θ+a)
    L * V * Lᵀ + distortion η (forcing (clock q N i) (lost q N i)) θ

theorem width_step (q h : ℝ) :
    Estimates.width (q*(1-h)) = Estimates.width q*rho h^2+(1-rho h^2) := by
  unfold Estimates.width rho
  ring

theorem atCov_step (hq : q ∈ Icc (1/2:ℝ) 1) (hn : 0 < N) (i : ℕ) (σ : Pattern (i+1)) :
    atCov q N (i+1) σ =
    let h := lost q N i
    let L := applyLetter (σ 0) h
    L * atCov q N i (fun j => σ j.succ) * Lᵀ +
      increment (1-rho h^2) (forcing (clock q N i) h) := by
  dsimp only
  rw [atCov,Arc.clock_step hq hn,width_step,add_smul,residue,atCov,
    Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,
    letter_right _ (lost_le hq hn i),smul_smul,increment]
  abel

theorem caged_prefix (hq : q ∈ Icc (1/2:ℝ) 1) (hn : 0 < N) (hη : |η| ≤ δ/2)
    (i : ℕ) (σ : Pattern i) (τ : BoolPattern i) (θ : ℝ) :
    Caged (δ/3) (atCov q N i σ) (offAxis η q N i σ τ θ) := by
  induction i generalizing θ with
  | zero =>
    simp [atCov,Estimates.width,clock_start hq hn,residue,offAxis,Caged]
  | succ i ih =>
    have hh := lost_le hq hn i
    have hc := forcing_le (clock_range hq hn i) hh
    have hz := forcing_nonneg (clock q N i) hh
    rw [atCov_step hq hn,offAxis]
    exact ((ih _ _ _).transport _).add (caged_increment hc hz hη θ)

theorem caged_end (hq : q ∈ Icc (1/2:ℝ) 1) (hn : 0 < N) (hη : |η| ≤ δ/2)
    (σ : Pattern N) (τ : BoolPattern N) :
    Caged (δ/3) (baseCov q N σ) (offAxis η q N N σ τ 0) := by
  simpa only [atCov,clock_end q hn,baseCov] using caged_prefix hq hn hη N σ τ 0

theorem offAxis_zero (q : ℝ) (N i : ℕ) (σ : Pattern i) (τ : BoolPattern i) (θ : ℝ) :
    offAxis 0 q N i σ τ θ = 0 := by
  induction i generalizing θ with
  | zero => rfl
  | succ i ih => simp [offAxis,distortion,ih]

end Rotation

#print axioms Rotation.caged_end
#print axioms Rotation.offAxis_zero

end
end Landau.Sharp.TriMoment
