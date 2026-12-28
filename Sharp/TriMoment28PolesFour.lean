module
public import Sharp.TriMoment28Poles
public import Sharp.TriMoment28Columns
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

open Arc (clock lost clock_start clock_end clock_range)
open scoped Matrix
variable {N : ℕ} {D : ℝ}

theorem four_cap (hh : h ∈ Icc (0:ℝ) 1) (v : TriGauss.Point)
    (hv : lengthSq v ≤ D) :
    four h pole4 v ≤ rho h^4 * pole4 v +
      (3*rho h^2*(1-rho h^2)*D) * pole2 v + (1-rho h^2)^2/2 * D^2 := by
  have hr := rho_mem hh
  have hp : 0 ≤ 1-rho h^2 := sub_nonneg.mpr (pow_le_one₀ hr.1 hr.2)
  have ht := (transverse_le v).trans hv
  have hu := transverse_nonneg v
  have hb : v 1^4+v 2^4 ≤ D^2 := by
    apply le_trans _ (pow_le_pow_left₀ hu ht 2)
    unfold transverse
    linarith only [sq_nonneg (v 1 * v 2)]
  have h₂ : 0 ≤ pole2 v := sq_nonneg _
  have h₄ : 0 ≤ pole4 v := by unfold pole4;positivity
  rw [four_fourth hh]
  apply le_trans (mul_le_of_le_one_left (by positivity) (pow_le_one₀ hr.1 hr.2))
  linarith only [mul_le_mul_of_nonneg_left hb (show 0 ≤ (1-rho h^2)^2/2 by positivity),
    mul_le_mul_of_nonneg_left ht (show 0 ≤ 3*rho h^2*(1-rho h^2)*pole2 v by positivity)]

theorem fourth_push (hh : h ∈ Icc (0:ℝ) 1) {s M D X Y : ℝ} (hM : 0 ≤ M) (hs : 0 ≤ s)
    (hx : X ≤ 3/4*s^2*M^2) (hy : Y ≤ s/2*M) (hd : D ≤ M) (hz : 0 ≤ D) :
    rho h^4 * X + (3*rho h^2*(1-rho h^2)*D) * Y + (1-rho h^2)^2/2 * D^2 ≤
      3/4*(s*rho h^2+(1-rho h^2))^2*M^2 := by
  have hr := rho_mem hh
  have hp : 0 ≤ 1-rho h^2 := sub_nonneg.mpr (pow_le_one₀ hr.1 hr.2)
  have ha := mul_le_mul_of_nonneg_left hx (show 0 ≤ rho h^4 by positivity)
  have hb := mul_le_mul_of_nonneg_left hy (show 0 ≤ 3*rho h^2*(1-rho h^2)*D by positivity)
  have hc := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz hd 2)
    (show 0 ≤ (1-rho h^2)^2/2 by positivity)
  have he := mul_le_mul_of_nonneg_left hd (show 0 ≤ 3*rho h^2*(1-rho h^2)*(s/2*M) by positivity)
  linarith only [ha,hb,hc,he,sq_nonneg ((1-rho h^2)*M)]

theorem pole4_bound (hq : q ∈ Icc (1/2:ℝ) 1) (hn : 5 ≤ N)
    (v : TriGauss.Point) (hv : v 0 = 0) (i : ℕ) :
    sample q N i v pole4 ≤ 3/4*Estimates.width (clock q N i)^2*lengthSq v^2 := by
  have hN : 0 < N := by omega
  induction i with
  | zero =>
    rw [clock_start hq hN,sample_zero]
    simp [Estimates.width,pole4,hv]
  | succ i ih =>
    let M := lengthSq v
    let D := clock q N i ^ 4 * M
    have hc := clock_range hq hN i
    have hh := lost_le hq hN i
    have hm := length_nonneg v
    have hu : clock q N i ^ 4 ≤ 1 := pow_le_one₀ hc.1.le hc.2
    have ha : ∀ σ : Pattern i, lengthSq (linear q N i σ *ᵥ v) ≤ D :=
      fun σ => (length_linear hq hN i σ v).le
    have hb := uniform_mono (fun σ => four_cap hh _ (ha σ))
    rw [uniform_add,uniform_add,uniform_scale,uniform_scale,uniform_const] at hb
    rw [sample_next,Arc.clock_step hq hN,width_step]
    have hd : D ≤ lengthSq v := mul_le_of_le_one_left hm hu
    have hz : 0 ≤ D := mul_nonneg (by positivity) hm
    exact hb.trans (fourth_push hh hm (sub_nonneg.mpr hu) ih
      (pole2_bounds hq hn v hv i).2 hd hz)

theorem side_fourth (hq : q ∈ Ico (1/2:ℝ) 1) (hn : 5 ≤ N)
    (v : TriGauss.Point) (hv : v 0 = 0) :
    uniform (fun σ => (sideMean (Estimates.width q) (linear q N N σ *ᵥ v) 0)^4) ≤
      3*(lengthSq v/2)^2 := by
  have hw := width_pos hq
  have ht := pole4_bound ⟨hq.1,hq.2.le⟩ hn v hv N
  rw [clock_end q (show 0 < N by omega)] at ht
  have he : (Real.sqrt (Estimates.width q))^4 = (Estimates.width q)^2 := by
    rw [show 4=2*2 by norm_num,pow_mul,Real.sq_sqrt hw.le]
  simp only [sideMean_zero hw,div_pow,he,uniform_div]
  rw [div_le_iff₀ (by positivity)]
  unfold sample pole4 at ht
  linarith only [ht]

end Rotation

#print axioms Rotation.pole4_bound
#print axioms Rotation.side_fourth

end
end Landau.Sharp.TriMoment
