module
public import Sharp.TriMoment28Blend
public import Sharp.TriMoment28Chart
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

open scoped Matrix MatrixOrder
variable {P R : TriGauss.Mat} {z k δ η s : ℝ} {N : ℕ}

theorem Caged.signed (h : Caged k P R) (z : ℝ) :
    (-(|z| * k)) • P ≤ z • R := by
  rcases le_total 0 z with hz|hz
  · rw [abs_of_nonneg hz,← mul_neg,← smul_smul]
    exact scale_le h.1 hz
  rw [abs_of_nonpos hz,neg_smul,← smul_smul]
  have he := neg_le_neg (scale_le h.2 (neg_nonneg.mpr hz))
  simpa only [neg_smul,neg_neg] using he

theorem blend_nearby (hc : Caged (δ/3) P R) (hp : P.PosDef) (hs : 0 ≤ s)
    (hd : δ ∈ Icc (0:ℝ) (1/200)) (hz : |z| < 2) :
    (blend s δ z P R).PosDef := by
  have hv : 0 ≤ (δ*s) • (1 : TriGauss.Mat) := by
    simpa using scale_le (show (0:TriGauss.Mat) ≤ 1 from Matrix.PosSemidef.one.nonneg)
      (mul_nonneg hd.1 hs)
  have ht := hp.smul (show 0 < 1-δ + -(|z| * (δ/3)) by
    linarith only [hd.2,mul_le_mul_of_nonneg_right hz.le hd.1])
  have hl : (1-δ + -(|z| * (δ/3))) • P ≤ blend s δ z P R := by
    rw [add_smul]
    exact add_le_add (le_add_of_nonneg_right hv) (hc.signed z)
  simpa using ht.add_posSemidef (Matrix.le_iff.mp hl)

theorem cov_extension (hq : q ∈ Ico (1/2:ℝ) 1) (hn : 0 < N)
    (hd : δ ∈ Icc (0:ℝ) (1/200)) (hη : |η| ≤ δ/2) (hz : z ∈ Icc (0:ℝ) 1) :
    ∀ᶠ u in 𝓝 z, ∀ (σ : Pattern N) (τ : BoolPattern N),
      (rescale (Estimates.width q) (physicalCov q δ η u N σ τ)).PosDef := by
  have ha : |z| < 2 := by rw [abs_of_nonneg hz.1]; linarith only [hz.2]
  filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds ha)] with u hu
  intro σ τ
  exact rescale_pos (width_pos hq)
    (blend_nearby (caged_end ⟨hq.1,hq.2.le⟩ hn hη σ τ)
      (base_pos hq hn σ) (width_pos hq).le hd hu)

end Rotation

#print axioms Rotation.cov_extension

end
end Landau.Sharp.TriMoment
