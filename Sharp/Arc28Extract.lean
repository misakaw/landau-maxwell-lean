module
public import Sharp.Arc28Evaluate
public import Sharp.TiltMixed28Targets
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


open PlaneHeat TiltMixed

def bias (q : ℝ) := loss q*omega q+omega q*(j₂ q-1/2)*q^2
def mult (q : ℝ) := -omega q*(j₂ q-1/2)

def numeratorAt (q y : ℝ) (M : Vector) : TiltMixed.Test → ℝ
  | .unit => M .k1
  | .u2 => (loss q)^2*M .kkk + (-2*loss q*omega q*(j₁ q-1/2))*M .kbk + (omega q*(j₁ q-1/2))^2*M .kbb
  | .v2 => (bias q)^2*M .k1+(mult q)^2*M .kaa+(loss q)^2*M .khh+2*bias q*mult q*M .ka+2*bias q*loss q*M .kh+2*mult q*loss q*M .kah
  | .g2 => M .kbb
  | .g4 => M .kbbbb
  | .q2 => M .kaa+(-2*q^2)*M .ka+q^4*M .k1
  | .q4 => M .kaaaa+(-4*q^2)*M .kaaa+6*q^4*M .kaa+(-4*q^6)*M .ka+q^8*M .k1
  | .vq => bias q*M .ka+(-q^2*bias q)*M .k1+mult q*M .kaa+(-q^2*mult q)*M .ka+loss q*M .kah+(-q^2*loss q)*M .kh
  | .hot => loss q*M .k1+(-amp (loss q) y)*M .kc
  | .cold => loss q*M .k1+amp (loss q) y*M .kc
  | .hot2 => (loss q)^2*M .k1+(-2*loss q*amp (loss q) y)*M .kc+(amp (loss q) y)^2*M .kcc
  | .time => projected q y M

def denominatorAt (q y : ℝ) : TiltMixed.Test → ℝ
  | .unit => 1
  | .u2 => (loss q)^3*(omega q)^2
  | .v2 => (loss q)^2*(omega q)^2
  | .g2 => loss q
  | .g4 => (loss q)^2
  | .q2 => (loss q)^2
  | .q4 => (loss q)^4
  | .vq => (loss q)^2*omega q
  | .hot => (loss q)^2
  | .cold => loss q
  | .hot2 => (loss q)^4
  | .time => timeDen q y

def extracts (q y : ℝ) (M : Vector) (i : TiltMixed.Test) :=
  numeratorAt q y M i / denominatorAt q y i

def observation (q y : ℝ) (w : State) :=
  values (data q y w) (leftVar q y w) (timeBound q y w)

theorem observation_eq (h : Range q y) (w : State) :
    observation q y w = extracts q y (features w) := by
  have hx := h.x_pos
  have hs := Real.sq_sqrt hx.le
  have ht : (Real.sqrt (loss q))^4 = (loss q)^2 := by
    rw [show (4:ℕ)=2*2 by decide,pow_mul,hs]
  funext i
  cases i
  case time => exact congrArg (fun N => N/timeDen q y) (time_id q y w).symm
  all_goals
    simp only [observation,values,data,extracts,numeratorAt,denominatorAt,bias,mult,
      leftVar,Sym.left,Sym.upper,covariance,mat,features,mono,indices,g₁,g₂,amp,
      div_pow,mul_pow,hs,ht]
    ring

theorem numerator_mean (P : Average) (q y : ℝ) (i : TiltMixed.Test) :
    P (fun w => numeratorAt q y (features w) i) = numeratorAt q y P.moments i := by
  cases i
  case time =>
    simp only [numeratorAt,projected,P.add,P.scale,axisForm,sideForm,covForm,avgAx,avgLat,avgCov]
  all_goals
    simp only [numeratorAt,P.add,P.scale]
    rfl

theorem expected (h : Range q y) (P : Average) (i : TiltMixed.Test) :
    P (fun w => observation q y w i) = extracts q y P.moments i := by
  simp only [observation_eq h,extracts,div_eq_inv_mul,P.scale,numerator_mean]

theorem denominator_pos (h : Range q y) (i : TiltMixed.Test) : 0 < denominatorAt q y i := by
  have hx := h.x_pos
  have hz := h.speed
  have hd := h.det_pos
  cases i <;> simp only [denominatorAt,timeDen] <;> positivity

#print axioms expected

end Arc

end
end Landau.Sharp
