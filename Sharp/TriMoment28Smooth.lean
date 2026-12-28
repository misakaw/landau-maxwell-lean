module
public import Sharp.TriMoment28Tangent
public import Sharp.TriMoment28Pose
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

open Estimates (velocity)
variable {s : ℝ} {N : ℕ}

theorem width_cont : Continuous (fun u => Estimates.width (root u)) := by
  have h := root_continuous
  unfold Estimates.width
  fun_prop

theorem inv_width_cont (hs : s ∈ Ioc (0:ℝ) (77/1521)) :
    ContinuousAt (fun u => 1/(2*Estimates.width (root u))) s := by
  apply continuousAt_const.div (continuousAt_const.mul width_cont.continuousAt)
  rw [Pi.mul_apply,width_id hs]
  exact mul_ne_zero (by norm_num) hs.1.ne'

theorem corr_cont (hs : s ∈ Ioc (0:ℝ) (77/1521)) (i : Fin 3) :
    ContinuousAt (fun u => logCorr (Estimates.width (root u)) i) s := by
  by_cases h : i = 0
  · simp only [logCorr,logRate,h,ite_true]
    exact (continuousAt_const.div width_cont.continuousAt
      (by rw [width_id hs];exact hs.1.ne')).add continuousAt_const
  simp only [logCorr,logRate,h,ite_false]
  exact (inv_width_cont hs).add continuousAt_const

theorem gamma_cont (hs : s ∈ Ioc (0:ℝ) (77/1521)) (hn : 0 < N)
    (σ : Pattern N) (i j : Fin 3) :
    ContinuousAt (fun u => gamma (root u) N σ i j) s := by
  have hx := ((grid_root hs).cov_cont hn σ i j).div
    velocity_cont.continuousAt (velocity_pos hs).ne'
  have hm := (width_speed_cov hs hn σ i j).continuousAt
  simp only [gamma,corrected,rescale_apply,rawVelocity,Matrix.of_apply]
  exact ((factor_speed hs i).continuousAt.mul
    (hx.sub (((corr_cont hs i).add (corr_cont hs j)).mul hm))).mul
    (factor_speed hs j).continuousAt

theorem gap_cont (hs : s ∈ Ioc (0:ℝ) (77/1521)) (hn : 0 < N)
    (σ : Pattern N) (i j : Fin 3) :
    ContinuousAt (fun u => gap (root u) N σ i j) s := by
  change ContinuousAt (fun u => target (Estimates.width (root u)) i j - reduced (root u) N σ i j) s
  apply ContinuousAt.sub _ (speed_reduced hs hn σ i j).continuousAt
  simp only [target,Matrix.diagonal_apply]
  split_ifs <;> first | exact continuousAt_const | exact continuousAt_const.add width_cont.continuousAt

theorem ray_rate_cont (hs : s ∈ Ioc (0:ℝ) (77/1521)) (hn : 0 < N)
    (σ : Pattern N) {i : ℕ} (hi : i < 3) (j : Fin 3) :
    ContinuousAt (fun u => rayRate (root u) N i σ j) s := by
  have hx := ((grid_root hs).dcol_cont hn σ i j).div
    velocity_cont.continuousAt (velocity_pos hs).ne'
  have hm := (width_speed_col hs hn σ hi j).continuousAt
  simp only [rayRate,sideRate,sideMean,Pi.smul_apply,smul_eq_mul,expand_entry,rawSide]
  exact (square_speed hs).continuousAt.mul ((factor_speed hs j).continuousAt.mul
    (hx.sub (((corr_cont hs j).sub (inv_width_cont hs)).mul hm)))

theorem axial_cont {Y : ℝ → ℝ} (hY : ContinuousAt Y s) (i : Fin 3) :
    ContinuousAt (fun u => axial (Y u) i) s := by
  fin_cases i
  · exact hY
  · exact continuousAt_const
  · exact continuousAt_const

theorem rate0_cont (hs : s ∈ Ioc (0:ℝ) (77/1521)) (hn : 0 < N)
    (σ : Pattern N) (j : Fin 3) :
    ContinuousAt (fun u => rate0 (root u) N σ j) s := by
  have hx := (((grid_root hs).dcol_cont hn σ 0 j).add
    (axial_cont velocity_cont.continuousAt j)).div
      velocity_cont.continuousAt (velocity_pos hs).ne'
  have hm := (width_speed_col hs hn σ (show 0 < 3 by decide) j).continuousAt.sub
    (axial_cont (root_continuous.continuousAt.pow 4) j)
  simp only [rate0,hotRate,expand_entry,rawAxial]
  exact (factor_speed hs j).continuousAt.mul (hx.sub ((corr_cont hs j).mul hm))

end Rotation

#print axioms Rotation.gamma_cont
#print axioms Rotation.rate0_cont
#print axioms Rotation.ray_rate_cont

end
end Landau.Sharp.TriMoment
