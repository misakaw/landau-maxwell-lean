module
public import Sharp.TriMoment28Restore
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

variable {P R : TriGauss.Mat} {δ z s η : ℝ} {N : ℕ}

/-- Interpolation in the transverse split, before rescaling space. -/
def blend (s δ z : ℝ) (P R : TriGauss.Mat) : TriGauss.Mat :=
  (1-δ) • P + (δ*s) • (1 : TriGauss.Mat) + z • R

theorem blend_lower (hc : Caged (δ/3) P R) (hp : 0 ≤ P) (hs : 0 ≤ s)
    (hd : 0 ≤ δ) (hz : z ∈ Icc (0:ℝ) 1) :
    (1-4*δ/3) • P ≤ blend s δ z P R := by
  have hu := hc.scale hz (by positivity) hp
  have hv : 0 ≤ (δ*s) • (1 : TriGauss.Mat) := by
    simpa using scale_le (show (0:TriGauss.Mat) ≤ 1 from Matrix.PosSemidef.one.nonneg)
      (mul_nonneg hd hs)
  rw [show 1-4*δ/3 = 1-δ + -(δ/3) by ring,add_smul]
  exact add_le_add (le_add_of_nonneg_right hv) hu.1

theorem blend_pos (hc : Caged (δ/3) P R) (hp : P.PosDef) (hs : 0 ≤ s)
    (hd : δ ∈ Icc (0:ℝ) (1/200)) (hz : z ∈ Icc (0:ℝ) 1) :
    (blend s δ z P R).PosDef := by
  have hl := blend_lower hc hp.posSemidef.nonneg hs hd.1 hz
  have ht := hp.smul (show 0 < 1-4*δ/3 by linarith only [hd.2])
  simpa using ht.add_posSemidef (Matrix.le_iff.mp hl)

theorem blend_lim (hc : Caged (δ/3) P R) (hp : 0 ≤ P)
    (hd : 0 ≤ δ) (hz : z ∈ Icc (0:ℝ) 1) :
    blend s δ z P R ≤ P + (δ*s) • (1 : TriGauss.Mat) := by
  have hu := hc.scale hz (by positivity) hp
  have hv : 0 ≤ (2*δ/3) • P := by simpa using scale_le hp (show 0 ≤ 2*δ/3 by positivity)
  unfold blend
  rw [add_right_comm]
  apply add_le_add_left
  apply le_trans (add_le_add_right hu.2 _)
  have hh : (1-δ) • P + (δ/3) • P + (2*δ/3) • P = P := by
    rw [← add_smul,← add_smul,show 1-δ+δ/3+2*δ/3 = 1 by ring,one_smul]
  exact (le_add_of_nonneg_right hv).trans_eq hh

def physicalCov (q δ η z : ℝ) (N : ℕ) (σ : Pattern N) (τ : BoolPattern N) :=
  blend (Estimates.width q) δ z (baseCov q N σ) (offAxis η q N N σ τ 0)

theorem physical_pos (hq : q ∈ Ico (1/2:ℝ) 1) (hn : 0 < N)
    (hd : δ ∈ Icc (0:ℝ) (1/200)) (hη : |η| ≤ δ/2) (hz : z ∈ Icc (0:ℝ) 1)
    (σ : Pattern N) (τ : BoolPattern N) :
    (physicalCov q δ η z N σ τ).PosDef := by
  have hw : 0 ≤ Estimates.width q :=
    sub_nonneg.mpr (pow_le_one₀ (show 0 ≤ q by linarith only [hq.1]) hq.2.le)
  exact blend_pos (caged_end ⟨hq.1,hq.2.le⟩ hn hη σ τ) (base_pos hq hn σ) hw hd hz

end Rotation

#print axioms Rotation.physical_pos
#print axioms Rotation.blend_lim

end
end Landau.Sharp.TriMoment
