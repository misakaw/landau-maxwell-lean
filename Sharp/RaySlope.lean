module
public import Sharp.RankRay
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7000000

open Landau.Dynamics Landau.Velocity.Walk


/-- A lower right slope, expressed without assuming differentiability. -/
def LowerRightSlope (f : ℝ → ℝ) (x d : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ y in 𝓝[>] x, d-ε < (f y-f x)/(y-x)

theorem log_lower_right {f : ℝ → ℝ} {v x k : ℝ} (hv : 0 < v)
    (h : ∀ y, x < y → Real.log (v+k*(y-x)) - Real.log v ≤ 2*(f y-f x)) :
    LowerRightSlope f x (k/v/2) := by
  have hh := (((hasDerivAt_id' x).sub_const x).const_mul k).const_add v
  have hp := hh.log (by simpa using hv.ne')
  simp only [sub_self,mul_zero,add_zero,mul_one] at hp
  have ht := (hasDerivWithinAt_iff_tendsto_slope' (show x ∉ Ioi x by simp)).mp
    hp.hasDerivWithinAt
  intro ε he
  have he' : k/v-2*ε < k/v := by linarith
  filter_upwards [ht.eventually (lt_mem_nhds he'),self_mem_nhdsWithin] with y hy hx
  rw [slope_def_field] at hy
  simp only [sub_self,mul_zero,add_zero] at hy
  have hw := div_le_div_of_nonneg_right (h y hx) (sub_nonneg.mpr (le_of_lt hx))
  rw [mul_div_assoc] at hw
  linarith only [hy,hw]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {q : ℕ} {B : Fin q → ℝ≥0 → Ω → ℝ}

theorem brownianPsi_lower_slope
    (hB : ∀ i, IsBrownianReal (B i) P) (hi : iIndepFun (fun i ω t => B i t ω) P)
    {c : ℝ≥0} (hc : c ≠ 0) (z : Space q) :
    LowerRightSlope (fun x : ℝ => brownianPsi P B x.toNNReal z) c
      (1/((c:ℝ)+q+r2 z)/2) := by
  have := r2_nonneg z
  apply log_lower_right (by positivity)
  intro y hy
  have hc' : 0 < (c:ℝ) := by positivity
  let t : ℝ≥0 := ⟨y-c,sub_nonneg.mpr hy.le⟩
  have he : c+t = y.toNNReal := by
    apply NNReal.eq
    rw [NNReal.coe_add,Real.coe_toNNReal _ (hc'.trans hy).le]
    change (c:ℝ)+(y-c) = y
    ring
  have hh := brownianPsi_gain hB hi hc t z
  rw [he] at hh
  rw [Real.toNNReal_coe,one_mul]
  exact hh

theorem rank_ray_lower_slope
    (hB : ∀ i, IsBrownianReal (B i) P) (hi : iIndepFun (fun i ω t => B i t ω) P)
    (hq : 0 < q) {k : ℝ} (hk : 0 < k) (n : ℝ) (u : ℝ≥0) (b : Space q) :
    LowerRightSlope (rankRay P B n k u b) 1 ((u:ℝ)/(3*(q:ℝ)+u+r2 b/k)) := by
  have hv : 0 < (3:ℝ)*q+u+r2 b/k := by
    have := r2_nonneg b
    positivity
  rw [show (u:ℝ)/(3*(q:ℝ)+u+r2 b/k) = 2*(u:ℝ)/(3*(q:ℝ)+u+r2 b/k)/2 by ring]
  apply log_lower_right hv
  intro y hy
  apply le_trans _ (rank_ray_loss hB hi hq hk hy.le (b := b) (n := n) (u := u))
  refine sub_le_sub ?_ le_rfl
  apply Real.log_le_log (by have := sub_pos.mpr hy; positivity)
  linarith only [mul_nonneg u.coe_nonneg (sq_nonneg (y-1))]

end
end Landau.Sharp
