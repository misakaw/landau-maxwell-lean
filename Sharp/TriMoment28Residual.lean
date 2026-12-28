module
public import Sharp.TriMoment28Poles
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

open Arc (clock_end)
open scoped Matrix

variable {N : ℕ}

def centered (q : ℝ) (N : ℕ) (σ : Pattern N) (v : TriGauss.Point) :=
  linear q N N σ *ᵥ v - q^3 • v

theorem transverse_sub (X Y : TriGauss.Point) :
    transverse (X-Y) ≤ 2*transverse X + 2*transverse Y := by
  simp only [transverse,Pi.sub_apply]
  linarith only [sq_nonneg (X 1+Y 1),sq_nonneg (X 2+Y 2)]

theorem transverse_add (X Y : TriGauss.Point) :
    transverse (X+Y) ≤ 2*transverse X + 2*transverse Y := by
  simpa [transverse] using transverse_sub X (-Y)

theorem transverse_scale (c : ℝ) (X : TriGauss.Point) :
    transverse (c • X) = c^2 * transverse X := by
  simp [transverse]
  ring

theorem centered_eq (hq : q ∈ Icc (1/2:ℝ) 1) (hn : 0 < N) (σ : Pattern N)
    (v : TriGauss.Point) (hv : v 0 = 0) :
    transverse (centered q N σ v) =
      (q^4 + (q^3)^2)*lengthSq v - pole2 (linear q N N σ *ᵥ v) -
      (2*q^3)*pairing v (linear q N N σ *ᵥ v) := by
  have he := length_linear hq hn N σ v
  rw [clock_end q hn] at he
  simp only [lengthSq,hv] at he
  simp only [centered,transverse,lengthSq,hv,pole2,pairing,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  linarith only [he]

theorem centered_cap (hq : q ∈ Icc (1/2:ℝ) 1) (hn : 0 < N)
    (σ : Pattern N) (v : TriGauss.Point) :
    transverse (centered q N σ v) ≤ 4 * lengthSq v := by
  have hp : 0 ≤ q := by linarith only [hq.1]
  have hl := length_nonneg v
  have ha := transverse_le (linear q N N σ *ᵥ v)
  rw [length_linear hq hn,clock_end q hn] at ha
  have hb := ha.trans (mul_le_of_le_one_left hl (pow_le_one₀ hp hq.2))
  have hc : transverse (q^3 • v) ≤ lengthSq v := by
    rw [transverse_scale]
    exact (mul_le_of_le_one_left (transverse_nonneg _)
      (pow_le_one₀ (by positivity) (pow_le_one₀ hp hq.2))).trans (transverse_le v)
  unfold centered
  exact (transverse_sub _ _).trans (by linarith only [hb,hc])

theorem centered_second (hq : q ∈ Icc (1/2:ℝ) 1) (hn : 5 ≤ N)
    (v : TriGauss.Point) (hv : v 0 = 0) :
    uniform (fun σ => transverse (centered q N σ v)) ≤
      Estimates.width q ^ 2 / 4 * lengthSq v := by
  have hN : 0 < N := by omega
  have hp : 0 < q := by linarith only [hq.1]
  have hd := length_nonneg v
  have ha := pair_lower hq hN N v hv
  have hb := (pole2_bounds hq hn v hv N).1
  rw [clock_end q hN] at ha hb
  simp only [centered_eq hq hN _ v hv,uniform_sub,uniform_scale,uniform_const]
  unfold sample at ha hb
  linarith only [hb,mul_le_mul_of_nonneg_left ha (show 0 ≤ 2*q^3 by positivity),
    mul_le_mul_of_nonneg_right (residual_le ⟨hp,hq.2⟩) hd]

theorem centered_fourth (hq : q ∈ Icc (1/2:ℝ) 1) (hn : 5 ≤ N)
    (v : TriGauss.Point) (hv : v 0 = 0) :
    uniform (fun σ => transverse (centered q N σ v)^2) ≤
      Estimates.width q ^ 2 * lengthSq v ^ 2 := by
  have hd := length_nonneg v
  have hu := uniform_mono (fun σ => show transverse (centered q N σ v)^2 ≤
      4*lengthSq v * transverse (centered q N σ v) by
    rw [sq]
    exact mul_le_mul_of_nonneg_right (centered_cap hq (by omega) σ v) (transverse_nonneg _))
  rw [uniform_scale] at hu
  linarith only [hu,mul_le_mul_of_nonneg_left (centered_second hq hn v hv)
    (show 0 ≤ 4*lengthSq v by positivity)]

end Rotation

#print axioms Rotation.centered_second
#print axioms Rotation.centered_fourth

end
end Landau.Sharp.TriMoment
