module
public import Sharp.TriMoment28Word
public import Sharp.TriMoment28Interval
public import Sharp.TriMoment28Den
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
open TriGauss Estimates
open Arc (clock clock_start clock_end lost)
open scoped Matrix MatrixOrder

def radius (q : ℝ) := (q^4-q^12)/2

/-- Conditional covariance before changing the longitudinal and transverse scales. -/
def baseCov (q : ℝ) (N : ℕ) (σ : Pattern N) : TriGauss.Mat :=
  Estimates.width q • (1 : TriGauss.Mat) + residue q N N σ

theorem radius_step (q h : ℝ) :
    radius (q*(1-h)) = radius q*rho h^2 + forcing q h := by
  unfold radius forcing rho
  ring

theorem forcing_nonneg (q : ℝ) (hh : h ∈ Icc (0:ℝ) 1) : 0 ≤ forcing q h := by
  have hm : rho h ≤ 1 :=
    pow_le_one₀ (sub_nonneg.mpr hh.2) (sub_le_self _ hh.1)
  have hl : 0 ≤ 1-rho h^4 := sub_nonneg.mpr (pow_le_one₀ (show 0 ≤ rho h by unfold rho; positivity) hm)
  unfold forcing
  positivity

variable {N : ℕ}

theorem residue_range (hq : q ∈ Icc (1/2:ℝ) 1) (hn : 0 < N) (i : ℕ) (σ : Pattern i) :
    Between (-radius (clock q N i)) (radius (clock q N i)/2) (residue q N i σ) := by
  induction i with
  | zero => simp [clock_start hq hn,Between,residue,radius]
  | succ i ih =>
    have hh := lost_le hq hn i
    have h₁ := (ih (fun j => σ j.succ)).rotate _ (letter_right (σ 0) hh)
    have h₂ := between_source.scale (forcing_nonneg (clock q N i) hh)
    rw [Arc.clock_step hq hn,radius_step]
    rw [residue]
    convert h₁.add h₂ using 1 <;> ring

theorem base_range (hq : q ∈ Icc (1/2:ℝ) 1) (hn : 0 < N) (σ : Pattern N) :
    Between (lower q) (upper q) (baseCov q N σ) := by
  have h := residue_range hq hn N σ
  rw [clock_end _ hn] at h
  have hs : Between (Estimates.width q) (Estimates.width q) (Estimates.width q • (1 : TriGauss.Mat)) :=
    ⟨le_rfl,le_rfl⟩
  unfold baseCov
  unfold lower upper
  unfold radius at h
  convert hs.add h using 1
  ring

theorem base_pos (hq : q ∈ Ico (1/2:ℝ) 1) (hn : 0 < N) (σ : Pattern N) :
    (baseCov q N σ).PosDef := by
  apply (base_range ⟨hq.1,hq.2.le⟩ hn σ).pos
  rw [lower_eq]
  have hp : (0:ℝ) < q := by linarith only [hq.1]
  have h₁ : 0 < Estimates.width q := sub_pos.mpr (pow_lt_one₀ hp.le hq.2 (by decide))
  positivity

end Rotation

#print axioms Rotation.base_range
#print axioms Rotation.base_pos

end
end Landau.Sharp.TriMoment
