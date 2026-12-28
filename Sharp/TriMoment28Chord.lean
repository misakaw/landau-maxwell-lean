module
public import Sharp.TriMoment28Chart
public import Sharp.TriMoment28Interpret
public import Sharp.TriMoment28Range
public import Sharp.TriSpeed28Order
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

open scoped Matrix MatrixOrder
open Estimates (lower upper)
variable {N : ℕ}

def chord (q : ℝ) (P : TriGauss.Mat) :=
  liftCov (Estimates.width q) ((lower q*upper q)⁻¹ • rawChord q P)

def metric (q : ℝ) (N : ℕ) (σ : Pattern N) := chord q (baseCov q N σ)
def reduced (q : ℝ) (N : ℕ) (σ : Pattern N) := rescale (Estimates.width q) (baseCov q N σ)

theorem width_pos (hq : q ∈ Ico (1/2:ℝ) 1) : 0 < Estimates.width q :=
  sub_pos.mpr (pow_lt_one₀ (show 0 ≤ q by linarith only [hq.1]) hq.2 (by decide))

theorem lower_pos (hq : q ∈ Ico (1/2:ℝ) 1) : 0 < lower q := by
  rw [Estimates.lower_eq]
  have hp := width_pos hq
  positivity

theorem upper_pos (hq : q ∈ Ico (1/2:ℝ) 1) : 0 < upper q := by
  rw [Estimates.upper_eq]
  have hp := width_pos hq
  positivity

theorem reduced_pos (hq : q ∈ Ico (1/2:ℝ) 1) (hn : 0 < N) (σ : Pattern N) :
    (reduced q N σ).PosDef :=
  rescale_pos (width_pos hq) (base_pos hq hn σ)

theorem inverse_bound (hq : q ∈ Ico (1/2:ℝ) 1) (hn : 0 < N) (σ : Pattern N) :
    (reduced q N σ)⁻¹ ≤ metric q N σ := by
  have hh := base_range ⟨hq.1,hq.2.le⟩ hn σ
  have hP := base_pos hq hn σ
  rw [reduced,inv_rescale (width_pos hq) hP]
  exact lift_mono _ (TriGauss.inv_le_chord _ _ _ hP
    (lower_pos hq) (upper_pos hq) hh.1 hh.2)

theorem coarse_bound (hq : q ∈ Ico (1/2:ℝ) 1) (hn : 0 < N) (σ : Pattern N) :
    (reduced q N σ)⁻¹ ≤
      liftCov (Estimates.width q) ((lower q)⁻¹ • (1 : TriGauss.Mat)) := by
  have hh := base_range ⟨hq.1,hq.2.le⟩ hn σ
  have hP := base_pos hq hn σ
  rw [reduced,inv_rescale (width_pos hq) hP]
  have h := TriGauss.inv_antitone _ _ (Matrix.PosDef.one.smul (lower_pos hq)) hP hh.1
  have he : (lower q • (1 : TriGauss.Mat))⁻¹ = (lower q)⁻¹ • (1 : TriGauss.Mat) := by
    apply Matrix.inv_eq_left_inv
    rw [Matrix.smul_mul,Matrix.one_mul,smul_smul,inv_mul_cancel₀ (lower_pos hq).ne',one_smul]
  rw [he] at h
  exact lift_mono _ h

end Rotation

#print axioms Rotation.inverse_bound
#print axioms Rotation.coarse_bound

end
end Landau.Sharp.TriMoment
