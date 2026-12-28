module
public import Sharp.TriMoment28Twist
public import Sharp.TriMoment28Frame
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

theorem square_speed (hs : s ∈ Ioc (0:ℝ) (77/1521)) :
    HasDerivAt (fun r => Real.sqrt (Estimates.width (root r))) (Real.sqrt s/(2*s)) s := by
  have hx : HasDerivAt (fun r => Estimates.width (root r)) 1 s :=
    (hasDerivAt_id' s).congr_of_eventuallyEq (width_near hs)
  apply (hx.sqrt (by rw [width_id hs];exact hs.1.ne')).congr_deriv
  rw [width_id hs]
  have h := hs.1
  have hh := Real.sqrt_pos.mpr h
  field_simp
  rw [Real.sq_sqrt h.le]

theorem speed_side (hs : s ∈ Ioc (0:ℝ) (77/1521)) (hn : 0 < N)
    (σ : Pattern N) {i : ℕ} (hi : i < 3) (j : Fin 3) :
    HasDerivAt (fun r => rayMean (root r) N i σ j)
      (rayRate (root s) N i σ j + chartDrift j * rayMean (root s) N i σ j) s := by
  have hh := (square_speed hs).mul ((factor_speed hs j).mul (width_speed_col hs hn σ hi j))
  simp only [rayMean,sideMean,Pi.smul_apply,smul_eq_mul,expand_entry]
  apply hh.congr_deriv
  simp only [rayRate,sideRate,sideMean,Pi.smul_apply,smul_eq_mul,expand_entry,
    rawSide,Pi.mul_apply,logCorr,width_id hs]
  ring

def position (q : ℝ) (N : ℕ) (a p r θ : ℝ) (σ : Pattern N) : TriGauss.Point :=
  a • axialMean q N σ + turned q N p r θ σ

def moving (q : ℝ) (N : ℕ) (a p r θ d : ℝ) :=
  meanMotion q N a (turnX θ p r) (turnY θ p r) d

def directTest (q : ℝ) (N : ℕ) (p r θ : ℝ) :=
  directMotion q N (turnX θ p r) (turnY θ p r)

variable {F : ℝ → ℝ} {d : ℝ}

theorem moving_deriv (hs : s ∈ Ioc (0:ℝ) (77/1521)) (hn : 0 < N)
    (hF : HasDerivAt F d s) (a p r : ℝ) (σ : Pattern N) (j : Fin 3) :
    HasDerivAt (fun u => position (root u) N a p r (F u) σ j)
      (moving (root s) N a p r (F s) d σ j +
        chartDrift j * position (root s) N a p r (F s) σ j) s := by
  have hh := (speed_hot hs hn σ j).const_mul a
  have h₁ := (deriv_first hF p r).mul (speed_side hs hn σ (show 1 < 3 by decide) j)
  have h₂ := (deriv_second hF p r).mul (speed_side hs hn σ (show 2 < 3 by decide) j)
  apply (hh.add (h₁.add h₂)).congr_deriv
  simp only [position,turned,ray,moving,meanMotion,mixing,combine,Pi.add_apply,
    Pi.smul_apply,smul_eq_mul]
  ring

theorem hot_test_deriv (hs : s ∈ Ioc (0:ℝ) (77/1521)) (hn : 0 < N)
    (hF : HasDerivAt F d s) (p r : ℝ) (σ : Pattern N) :
    HasDerivAt (fun u => turned (root u) N p r (F u) σ 0)
      (directTest (root s) N p r (F s) σ 0 + (chartDrift 0-1/2)*turned (root s) N p r (F s) σ 0 +
        d * turned (root s) N (-r) p (F s) σ 0) s := by
  have h₁ := (deriv_first hF p r).mul (speed_side hs hn σ (show 1 < 3 by decide) 0)
  have h₂ := (deriv_second hF p r).mul (speed_side hs hn σ (show 2 < 3 by decide) 0)
  apply (h₁.add h₂).congr_deriv
  simp only [turned,ray,directTest,directMotion,combine,rayRate,rayMean,rayDirect,
    (twist_perp _ _ _).1,(twist_perp _ _ _).2,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem position_deriv (q : ℝ) (a p r : ℝ) (σ : Pattern N) (j : Fin 3)
    (hF : HasDerivAt F d s) :
    HasDerivAt (fun u => position q N a p r (F u) σ j)
      (d * turned q N (-r) p (F s) σ j) s := by
  exact (turn_deriv q N p r σ j hF).const_add (a*axialMean q N σ j)

theorem Ready.moving_bound (h : Ready q N) (a p r θ d : ℝ) :
    uniform (fun σ => bill (metric q N σ) (moving q N a p r θ d σ)) ≤
      (2/5)*(a^2/3)+(59/100+(5/3)*d^2)*((p^2+r^2)/2) := by
  simpa only [moving,twist_length] using h.motion_bound a (turnX θ p r) (turnY θ p r) d

theorem Ready.direct_estimate (h : Ready q N) (p r θ : ℝ) :
    uniform (fun σ => (directTest q N p r θ σ 0)^2) ≤ 89/1000*((p^2+r^2)/2) := by
  simpa only [directTest,twist_length] using h.direct_bound (turnX θ p r) (turnY θ p r)

end Rotation

#print axioms Rotation.moving_deriv
#print axioms Rotation.hot_test_deriv
#print axioms Rotation.Ready.moving_bound

end
end Landau.Sharp.TriMoment
