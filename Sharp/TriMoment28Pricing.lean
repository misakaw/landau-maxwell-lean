module
public import Sharp.TriMoment28Instances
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
open Landau.Velocity (vdot)
variable {N : ℕ}

def axialMetric (N : ℕ) : TensorField N :=
  fun _ => Matrix.diagonal ![(1:ℝ),0,0]

theorem axial_respects (N : ℕ) : Respects (axialMetric N) :=
  fun b _ => Across.diag b ![(1:ℝ),0,0] rfl

theorem axial_moment (U : VectorField N) :
    moment (axialMetric N) U U = uniform (fun σ => (U σ 0)^2) := by
  unfold moment
  apply congrArg uniform
  funext σ
  simp [axialMetric,vdot,Matrix.mulVec_diagonal,Fin.sum_univ_succ,pow_two]

def meanMotion (q : ℝ) (N : ℕ) (a p r z : ℝ) :=
  mixing (rate0 q N) (rayRate q N 1) (rayRate q N 2)
    (rayMean q N 1) (rayMean q N 2) a p r z

theorem Ready.hot_moment (h : Ready q N) :
    3*moment (metric q N) (rate0 q N) (rate0 q N) ≤ 2/5 := by
  have hu := h.hot
  rw [uniform_scale] at hu
  exact hu

theorem Ready.cold_moment (h : Ready q N) :
    2*moment (metric q N) (rayRate q N 1) (rayRate q N 1) ≤ 59/100 := by
  have hu := h.cold
  rw [uniform_scale] at hu
  exact hu

theorem Ready.angle_moment (h : Ready q N) :
    2*moment (metric q N) (rayMean q N 1) (rayMean q N 1) ≤ 5/3 := by
  have hu := h.angle
  rw [uniform_scale] at hu
  exact hu

theorem Ready.direct_moment (h : Ready q N) :
    2*moment (axialMetric N) (rayDirect q N 1) (rayDirect q N 1) ≤ 89/1000 := by
  have hu := h.direct
  rw [uniform_scale] at hu
  rw [axial_moment]
  have he (σ : Pattern N) : rayDirect q N 1 σ 0 = direct1 q N σ := by
    simp [rayDirect,direct1,directRate]
    ring
  simpa only [he] using hu

theorem Ready.motion_bound (h : Ready q N) (a p r z : ℝ) :
    uniform (fun σ => bill (metric q N σ) (meanMotion q N a p r z σ)) ≤
      (2/5)*(a^2/3)+(59/100+(5/3)*z^2)*((p^2+r^2)/2) := by
  change moment (metric q N) (meanMotion q N a p r z) (meanMotion q N a p r z) ≤ _
  rw [meanMotion,h.rates.mixed (means q N) (metric_respects q N) h.fixed]
  have hd : 0 ≤ p^2+r^2 := by positivity
  linarith only [mul_le_mul_of_nonneg_left h.hot_moment (sq_nonneg a),
    mul_le_mul_of_nonneg_left h.cold_moment hd,
    mul_le_mul_of_nonneg_left h.angle_moment (mul_nonneg hd (sq_nonneg z))]

def ray (q : ℝ) (N : ℕ) (p r : ℝ) :=
  combine (rayMean q N 1) (rayMean q N 2) p r

def directMotion (q : ℝ) (N : ℕ) (p r : ℝ) :=
  combine (rayDirect q N 1) (rayDirect q N 2) p r

theorem Ready.turn_bound (h : Ready q N) (p r : ℝ) :
    uniform (fun σ => bill (metric q N σ) (ray q N p r σ)) ≤ 5/3*((p^2+r^2)/2) := by
  change moment (metric q N) (ray q N p r) (ray q N p r) ≤ _
  rw [ray,(means q N).diagonal (metric_respects q N)]
  linarith only [mul_le_mul_of_nonneg_left h.angle_moment (show 0 ≤ p^2+r^2 by positivity)]

theorem Ready.direct_bound (h : Ready q N) (p r : ℝ) :
    uniform (fun σ => (directMotion q N p r σ 0)^2) ≤ 89/1000*((p^2+r^2)/2) := by
  rw [← axial_moment,directMotion,h.directions.diagonal (axial_respects N)]
  linarith only [mul_le_mul_of_nonneg_left h.direct_moment (show 0 ≤ p^2+r^2 by positivity)]

end Rotation

#print axioms Rotation.Ready.motion_bound
#print axioms Rotation.Ready.turn_bound
#print axioms Rotation.Ready.direct_bound

end
end Landau.Sharp.TriMoment
