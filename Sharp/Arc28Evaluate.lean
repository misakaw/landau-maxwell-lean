module
public import Sharp.Arc28Projection
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Arc

open Landau.Dynamics Landau.Velocity.Atom

variable {p q x y l u v z c : ℝ}


open PlaneHeat

def axisForm (q y : ℝ) (M : Vector) :=
  projAx (loss q) (amp (loss q) y) (loss q*omega q+omega q*j₁ q*q^2)
    (-omega q*j₁ q) (loss q) (-omega q*j₂ q) (loss q) M

def sideForm (q y : ℝ) (M : Vector) :=
  projLat (loss q) (amp (loss q) y) (loss q*omega q+omega q*(j₂ q-1/2)*q^2)
    (-omega q*(j₂ q-1/2)) (loss q) (omega q*(j₁ q-1/2)) (-loss q) M

def covForm (q y : ℝ) (M : Vector) :=
  let x := loss q
  let z := omega q
  let r := amp x y
  projCov x r (x*z*(1-2*j₁ q)) (x*z*y+2*z*j₁ q*r) (-x*r)
    (x*z*y+z*(j₁ q+j₂ q)*r) (-x*r)
    (x*z*(1-2*j₂ q)) (-x*z*y-2*z*j₂ q*r) (x*r) M

def projected (q y : ℝ) (M : Vector) :=
  lowerDet q y*(2*axisForm q y M+y*loss q*sideForm q y M)+covForm q y M

theorem axis_id (q y : ℝ) (w : State) :
    axisForm q y (features w) = (covariance q y w).adj.form (f₁ q w) (f₂ q w) := by
  rw [axisForm,valueAx]
  unfold covariance mat amp f₁ f₂
  congr 1 <;> ring

theorem side_id (q y : ℝ) (w : State) :
    sideForm q y (features w) = (covariance q y w).adj.form (g₁ q w) (g₂ q w) := by
  rw [sideForm,valueLat]
  unfold covariance mat amp g₁ g₂
  congr 1 <;> ring

theorem cov_id (q y : ℝ) (w : State) :
    covForm q y (features w) = (covariance q y w).variation (covVel q y w) := by
  simp only [covForm,valueCov,covVel,covariance,mat,amp]
  congr 2 <;> ring

theorem time_id (q y : ℝ) (w : State) :
    projected q y (features w) = timeNum q y w := by
  rw [projected,axis_id,side_id,cov_id]
  rfl

theorem time_expectation (q y : ℝ) (P : Average) :
    P (timeBound q y) = projected q y P.moments/timeDen q y := by
  change P (fun w => timeNum q y w/timeDen q y) = _
  simp_rw [← time_id]
  simp only [div_eq_inv_mul,P.scale,projected,P.add,axisForm,sideForm,covForm,avgAx,avgLat,avgCov]

#print axioms time_expectation

end Arc

end
end Landau.Sharp
