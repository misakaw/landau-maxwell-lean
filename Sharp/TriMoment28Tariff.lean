module
public import Sharp.TriMoment28QPath
public import Sharp.TriMoment28Travel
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

open scoped Matrix
open TriGauss (squareTrace Point)
variable {N : ℕ} {l s t Q : ℝ}

/-- Cost of a finite Gaussian motion, after the coordinate correction. -/
def cost (N : ℕ) (C : Draw N → TriGauss.Mat) (V : Draw N → Point) (B : Draw N → TriGauss.Mat) :=
  avg N (fun i => bill (C i)⁻¹ (V i) + squareTrace (B i) (C i)⁻¹ / 2)

theorem cost_mean (N : ℕ) (C : Draw N → TriGauss.Mat) (V : Draw N → Point) :
    cost N C V 0 = avg N (fun i => bill (C i)⁻¹ (V i)) := by
  simp only [cost,squareTrace,Pi.zero_apply,Matrix.zero_mul,Matrix.trace_zero,zero_div,add_zero]

theorem cost_variance (N : ℕ) (C B : Draw N → TriGauss.Mat) :
    cost N C 0 B = avg N (fun i => squareTrace (B i) (C i)⁻¹ / 2) := by
  simp [cost,bill,Landau.Velocity.vdot]

theorem Ready.base_cost (h : Ready q N) (hl : 0 ≤ l) (hα : 0 < 1-Estimates.width q*l)
    (V : Draw N → Point) (hv : avg N (fun i => bill (metric q N (plane N i)) (V i)) ≤ c) :
    avg N (fun i => bill (commonCov q l N i)⁻¹ (V i)) ≤ c/(1-Estimates.width q*l) := by
  have hh := avg_mono (fun i => TriGauss.mixCovariance_quadratic_le _ _ _ l (V i)
    (reduced_pos h.clock h.pos (plane N i)) (inverse_bound h.clock h.pos (plane N i))
    (width_pos h.clock).le hl hα)
  rw [avg_scale] at hh
  rw [div_eq_inv_mul]
  exact hh.trans (mul_le_mul_of_nonneg_left hv (inv_nonneg.mpr hα.le))

theorem Ready.cov_cost (h : Ready q N) (hl : 0 ≤ l) (hα : 0 < 1-Estimates.width q*l) :
    avg N (fun i => squareTrace (commonSlope q l N i) (commonCov q l N i)⁻¹/2) ≤
      69/100 + 31/100*(l/(1-Estimates.width q*l)) +
        63/100*(l/(1-Estimates.width q*l))^2 := by
  unfold commonSlope commonCov
  rw [avg_plane N (fun σ => squareTrace (P1 q l N σ) (Q1 q l N σ)⁻¹/2)]
  linarith only [Q1_squareTrace_uniform_le q N h l hl hα]

theorem Ready.total_cost (h : Ready q N) (hl : 0 ≤ l) (hα : 0 < 1-Estimates.width q*l)
    (v : Tag) (F D : Phase N) (hd : Arc.uniform (fun τ => (D τ)^2) ≤ c) :
    cost N (commonCov q l N) (fast q v F D) (commonSlope q l N) ≤
      ((2/5)*v.axis + (59/100+(5/3)*c)*v.L)/(1-Estimates.width q*l) +
      (69/100 + 31/100*(l/(1-Estimates.width q*l)) +
       63/100*(l/(1-Estimates.width q*l))^2) := by
  rw [cost,avg_add]
  exact add_le_add (h.base_cost hl hα _ (h.fast_cost v F D hd)) (h.cov_cost hl hα)

theorem small_turn {a b : ℝ} (ha : a ≤ 1/200) (hb : 0 ≤ b) :
    (5/3*b)/(1-a) ≤ 17/10*b := by
  rw [div_le_iff₀ (show 0 < 1-a by linarith)]
  linarith only [hb,mul_le_mul_of_nonneg_right ha hb]

theorem Ready.perp_cost (h : Ready q N) (hl : 0 ≤ l)
    (ha : Estimates.width q*l ≤ 1/200) (v : Tag) (F : Phase N) :
    cost N (commonCov q l N) (vect q v.perp F) 0 ≤ 17/10*v.L := by
  rw [cost_mean]
  have hh := h.base_cost hl (by linarith only [ha]) _ (h.vect_cost v.perp F)
  rw [Tag.L_perp] at hh
  exact hh.trans (small_turn ha v.L_nonneg)

theorem Ready.joint_cost (h : Ready q N) (hl : 0 ≤ l)
    (ha : Estimates.width q*l ≤ 1/200) (v : Tag) (F D : Phase N) (hc : 0 ≤ c)
    (hd : Arc.uniform (fun τ => (D τ)^2) ≤ c) :
    cost N (commonCov q l N) (angularStep q v F D) 0 ≤ 17/10*(v.L*c) := by
  rw [cost_mean]
  have hh := h.base_cost hl (by linarith only [ha]) _ (h.angular_cost v F D hd)
  rw [mul_assoc (5/3) v.L] at hh
  exact hh.trans (small_turn ha (mul_nonneg v.L_nonneg hc))

theorem Ready.trace_est (h : Ready q N) (hl : 0 ≤ l)
    (ha : Estimates.width q*l ≤ 1/200) :
    avg N (fun i => sideTr (commonCov q l N i)⁻¹) ≤ 44/25 := by
  unfold commonCov
  rw [avg_plane N (fun σ => sideTr (Q1 q l N σ)⁻¹)]
  simpa only [transverse_trace_eq] using
    Q1_transverse_trace_uniform_le_44_25 q N h l hl ha

theorem Ready.axis_est (h : Ready q N) (hl : 0 ≤ l)
    (hw : Estimates.width q ≤ 77/1521) (ha : Estimates.width q*l ≤ 1/200)
    (i : Draw N) :
    (commonCov q l N i)⁻¹ 0 0 ≤ 341/500 :=
  Q1_hot_precision_le_682 _ _ h _ l hl hw ha

end Rotation

#print axioms Rotation.Ready.total_cost
#print axioms Rotation.Ready.perp_cost
#print axioms Rotation.Ready.joint_cost
#print axioms Rotation.Ready.trace_est

end
end Landau.Sharp.TriMoment
