module
public import Sharp.TriMoment28WBounds
public import Sharp.TriMoment28Direction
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

open Arc (clock lost clock_start clock_end clock_range lost_range)
open scoped Matrix

variable {N : ℕ}

theorem small_step (hq : q ∈ Icc (1/2:ℝ) 1) (hn : 5 ≤ N) (i : ℕ) :
    lost q N i ∈ Icc (0:ℝ) (1/5) := by
  have hl := lost_range hq (show 0 < N by omega) i
  exact ⟨hl.1,hl.2.trans (one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hn))⟩

theorem rec_pairing (q : ℝ) (N i : ℕ) (v : TriGauss.Point) :
    sample q N (i+1) v (pairing v) =
      meanFactor (lost q N i) * sample q N i v (pairing v) := by
  rw [sample_next, sample, sample, ← uniform_scale]
  exact congrArg uniform (funext fun _ => four_mean _ _ _)

theorem rec_pole2 (hq : q ∈ Icc (1/2:ℝ) 1) (hn : 0 < N) (i : ℕ) (v : TriGauss.Point) :
    sample q N (i+1) v pole2 =
      rho (lost q N i)^2 * (poleCoeff (lost q N i) * sample q N i v pole2 +
        (1-rho (lost q N i)^2)/2*(clock q N i ^ 4 * lengthSq v)) := by
  rw [sample_next,sample,sample]
  simp only [four_square (lost_le hq hn i),length_linear hq hn,uniform_scale,
    uniform_add,uniform_const,poleCoeff]

theorem pair_lower (hq : q ∈ Icc (1/2:ℝ) 1) (hn : 0 < N) (i : ℕ)
    (v : TriGauss.Point) (hv : v 0 = 0) :
    clock q N i ^ 3 * lengthSq v ≤ sample q N i v (pairing v) := by
  induction i with
  | zero =>
    rw [clock_start hq hn,sample_zero]
    simp [lengthSq,pairing,hv,pow_two]
  | succ i ih =>
    rw [rec_pairing,Arc.clock_step hq hn,mul_pow]
    have hp := (clock_range hq hn i).1
    have hd := length_nonneg v
    have hm : 0 ≤ meanFactor (lost q N i) := by unfold meanFactor rho;positivity
    linarith only [mul_le_mul_of_nonneg_left ih hm,
      mul_le_mul_of_nonneg_left (mean_le (lost q N i))
        (show 0 ≤ clock q N i ^ 3 * lengthSq v by positivity)]

theorem pole2_bounds (hq : q ∈ Icc (1/2:ℝ) 1) (hn : 5 ≤ N)
    (v : TriGauss.Point) (hv : v 0 = 0) (i : ℕ) :
    sample q N i v pole2 ∈ Icc (coldLoss (clock q N i)*lengthSq v)
      (Estimates.width (clock q N i)/2 * lengthSq v) := by
  have hN : 0 < N := by omega
  induction i with
  | zero =>
    rw [clock_start hq hN,sample_zero]
    simp [coldLoss,Estimates.width,pole2,hv]
  | succ i ih =>
    have hh := lost_le hq hN i
    have hc := coeff_ok (small_step hq hn i)
    have hd := length_nonneg v
    have hx := mul_nonneg (sq_nonneg (rho (lost q N i))) hc
    rw [rec_pole2 hq hN,Arc.clock_step hq hN]
    constructor
    · linarith only [mul_le_mul_of_nonneg_left ih.1 hx,
        mul_le_mul_of_nonneg_right (lower_push (clock q N i) (lost q N i)) hd]
    · linarith only [mul_le_mul_of_nonneg_left ih.2 hx,
        mul_le_mul_of_nonneg_right (upper_push (clock_range hq hN i) hh) hd]

end Rotation

#print axioms Rotation.pair_lower
#print axioms Rotation.pole2_bounds

end
end Landau.Sharp.TriMoment
