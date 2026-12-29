module
public import Sharp.TriEntropy28Physical
public import Sharp.TriSpeed28TreeBounds
public import Sharp.TriMoment28Tariff
public import Sharp.TriGauss28PosteriorColdMoments
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped Matrix ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 4096

namespace TriEntropy
open TriBayes TriGauss AngleMix

variable {n : ℕ} {w : Fin n → ℝ}

open TriMoment TriMoment.Rotation Digits.Uni
variable {q δ η l z : ℝ} {N : ℕ}

theorem avg_swap (N : ℕ) (f : Pattern N → BoolPattern N → ℝ) :
    avg N (fun i => f (plane N i) (coin N i)) =
      uniform (fun σ => Arc.uniform (fun τ => f σ τ)) := by
  rw [avg_split N (fun τ σ => f σ τ)]
  unfold Arc.uniform uniform
  rw [← Finset.mul_sum,← Finset.mul_sum,Finset.sum_comm]
  ring

theorem cold_norm (V : Point3) : coldNormSq V = transverse V := by
  rw [coldNormSq,Fin.sum_univ_two]
  rfl

theorem cold_trace (Q : TriGauss.Mat) : coldTraceInv Q = sideTr Q⁻¹ := rfl

theorem common_trace (h : Ready q N) (hl : 0 ≤ l) (ha : Estimates.width q*l ≤ 1/200) :
    avg N (fun i => coldTraceInv (commonCov q l N i)) ≤ 44/25 :=
  h.trace_est hl ha

theorem Admissible.mixed_proper (h : Admissible q δ η) (hn : 0 < N)
    (hz : z ∈ Icc (0:ℝ) 1) : Proper (chance N) (mixedCov q δ η N z) :=
  ⟨chance_nonneg N, chance_sum N, (mixed_near h.clock hn h.deficit h.split hz).self_of_nhds⟩

theorem Admissible.mixed_hot (h : Admissible q δ η) (hn : 0 < N)
    (hw : Estimates.width q ≤ 77/1521) (hz : z ∈ Icc (0:ℝ) 1) (i : Draw N) :
    (mixedCov q δ η N z i)⁻¹ 0 0 ≤ 69/100 :=
  Q3_hot_precision_le_069 q δ η z N h.clock hn h.deficit h.split hz _ _ hw

theorem Admissible.mixed_cold (h : Admissible q δ η) (hr : Ready q N)
    (hz : z ∈ Icc (0:ℝ) 1) :
    avg N (fun i => (coldTraceInv (mixedCov q δ η N z i))^2) ≤ 14/3 := by
  unfold mixedCov
  rw [avg_swap N (fun σ τ => (coldTraceInv (Q3 q δ η z N σ τ))^2)]
  simpa only [cold_trace,transverse_trace_eq] using
    Q3_transverse_square_uniform_le_14_3 q δ η z N hr h.deficit h.split hz

theorem Admissible.mixed_cost (h : Admissible q δ η) (hn : 0 < N) (hz : z ∈ Icc (0:ℝ) 1) :
    cost N (mixedCov q δ η N z) 0 (mixedSlope q η N) ≤ 7/40*δ^2 := by
  have hb := Q3_P3_squareTrace_uniform_le q δ η z N h.clock hn h.deficit h.split hz
  have hx : δ / (3*(1-4*δ/3)) ≤ (50/149)*δ := by
    rw [div_le_iff₀ (by linarith only [h.deficit.2])]
    linarith only [mul_le_mul_of_nonneg_right h.deficit.2 h.deficit.1]
  have hs := sq_le_sq₀ (div_nonneg h.deficit.1 (by linarith only [h.deficit.2]))
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 50/149) h.deficit.1) |>.mpr hx
  rw [cost_variance]
  unfold mixedCov mixedSlope
  simp only [div_eq_inv_mul]
  rw [avg_scale,avg_swap N (fun σ τ =>
    squareTrace (P3 q η N σ τ) (Q3 q δ η z N σ τ)⁻¹)]
  linarith only [hb,hs,sq_nonneg δ]

#print axioms Admissible.mixed_cost
#print axioms Admissible.mixed_cold

end TriEntropy
end
end Landau.Sharp
