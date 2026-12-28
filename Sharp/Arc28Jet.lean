module
public import Sharp.TiltMixed28Budget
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

/-- Real and imaginary coordinates of the damped rotation Z, the
traceless covariance L, and their clock derivatives. -/
inductive Coord
  | zr | zi | lr | li | dzr | dzi | dlr | dli
  deriving DecidableEq, Fintype

abbrev State := Coord → ℝ

/-- In a step with damping 1-h the odd factor e has square h(2-h).
The step value is a + h·d + e·b. This representation is exact. -/
structure Jet where
  base : ℝ
  drift : ℝ
  noise : ℝ

def Jet.eval (h e : ℝ) (J : Jet) := J.base+h*J.drift+e*J.noise

def Jet.mul (h : ℝ) (U V : Jet) : Jet :=
  ⟨U.base*V.base,
    U.drift*V.base+U.base*V.drift+h*U.drift*V.drift+(2-h)*U.noise*V.noise,
    (U.base+h*U.drift)*V.noise+U.noise*(V.base+h*V.drift)⟩

def Jet.scale (k : ℝ) (U : Jet) : Jet := ⟨k*U.base,k*U.drift,k*U.noise⟩

theorem Jet.mul_eval (e : ℝ) (he : e^2 = h*(2-h)) (U V : Jet) :
    (U.mul h V).eval h e = U.eval h e*V.eval h e := by
  unfold eval mul
  dsimp only
  linarith only [congrArg (fun t => t*U.noise*V.noise) he]

theorem Jet.mul_scale (h k l : ℝ) (U V : Jet) :
    (U.scale k).mul h (V.scale l) = (U.mul h V).scale (k*l) := by
  unfold scale mul
  congr 1 <;> ring

def mono (z : State) : List Coord → ℝ
  | [] => 1
  | i::is => z i*mono z is

def monomial (h : ℝ) (Z : Coord → Jet) : List Coord → Jet
  | [] => ⟨1,0,0⟩
  | i::is => (Z i).mul h (monomial h Z is)

theorem mono_base (Z : Coord → Jet) (h : ℝ) (I : List Coord) :
    (monomial h Z I).base = mono (fun i => (Z i).base) I := by
  induction I with
  | nil => rfl
  | cons i I ih => simp only [monomial,Jet.mul,ih,mono]

theorem mono_eval (Z : Coord → Jet) {e : ℝ} (he : e^2 = h*(2-h)) (I : List Coord) :
    (monomial h Z I).eval h e = mono (fun i => (Z i).eval h e) I := by
  induction I with
  | nil => simp [monomial,mono,Jet.eval]
  | cons i I ih => rw [monomial,Jet.mul_eval e he,ih,mono]

theorem mono_average (Z : Coord → Jet) {e : ℝ} (he : e^2 = h*(2-h)) (I : List Coord) :
    (mono (fun i => (Z i).eval h e) I+mono (fun i => (Z i).eval h (-e)) I)/2 =
      mono (fun i => (Z i).base) I + h*(monomial h Z I).drift := by
  rw [← mono_eval Z he,← mono_eval Z (show (-e)^2=h*(2-h) by rw [neg_sq,he]),← mono_base Z h]
  unfold Jet.eval
  ring

theorem mono_scale (Z : Coord → Jet) (h k : ℝ) (I : List Coord) :
    monomial h (fun i => (Z i).scale k) I = (monomial h Z I).scale (k^I.length) := by
  induction I with
  | nil => simp [monomial,Jet.scale]
  | cons i I ih =>
    rw [monomial,ih,Jet.mul_scale,List.length_cons,pow_succ',monomial]

#print axioms mono_average
#print axioms mono_scale

end Arc

end
end Landau.Sharp
