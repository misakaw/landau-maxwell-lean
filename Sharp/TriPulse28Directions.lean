module
public import Sharp.TriPulse28Scalar
public import Sharp.TriMoment28Launch
public import Sharp.HighLaw28Fourier
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped Matrix ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 4096

namespace TriPulse
open Landau.Velocity.Atom Landau.Dynamics

variable {h q δ η t θ : ℝ}

open TriMoment TriMoment.Rotation
open HighLaw28 (phase angularFrequency)
abbrev V := Space 3

def signVal (b : Bool) (a : ℝ) := if b then a else -a
def amp (h : ℝ) := Real.sqrt (2*h)
def hot (j b : Bool) (h : ℝ) (k : V) := (applyLetter (j,b) h)ᵀ *ᵥ k
def tilt (a : ℝ) (k : V) := (cold a)ᵀ *ᵥ k
def cool (b : Bool) (h : ℝ) (k : V) := tilt (signVal b (amp h)) k

def hotP (j : Bool) (h : ℝ) (k : V) : V :=
  if j then ![-factor h*k 0,-factor h*k 1,(h-2)*k 2]
  else ![-factor h*k 0,(h-2)*k 1,-factor h*k 2]

def hotZ (j : Bool) (h : ℝ) (k : V) : V :=
  let r := rho h * Real.sqrt (factor h)
  if j then ![r*k 1,-r*k 0,0] else ![r*k 2,0,-r*k 0]

def coolP (h : ℝ) (k : V) : V :=
  let r := - Real.sinc (amp h/2)^2
  ![0,r*k 1,r*k 2]

def coolZ (h : ℝ) (k : V) : V :=
  let r := Real.sqrt 2 * Real.sinc (amp h)
  ![0,r*k 2,-r*k 1]

theorem hot_eq (hh : 0 ≤ h) (j b : Bool) (k : V) :
    hot j b h k = k + h • hotP j h k + signVal b (Real.sqrt h) • hotZ j h k := by
  have hs : sine h = Real.sqrt h * Real.sqrt (factor h) := Real.sqrt_mul hh _
  funext i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  cases j <;> cases b <;> fin_cases i <;>
    simp [hot,hotP,hotZ,signVal,applyLetter,damp,turn,signSine,hs,rho,factor,
      Matrix.mulVec,dotProduct,Fin.sum_univ_succ] <;> ring

theorem cos_amp (hh : 0 ≤ h) : Real.cos (amp h) = 1 + h * (-Real.sinc (amp h/2)^2) := by
  have ha := Pulse.cos_diff (amp h)
  rw [show amp h ^ 2 = 2*h from Real.sq_sqrt (by positivity)] at ha
  linarith only [ha]

theorem sin_amp (h : ℝ) :
    Real.sin (amp h) = Real.sqrt h * (Real.sqrt 2 * Real.sinc (amp h)) := by
  have hx : Real.sqrt h * Real.sqrt 2 = amp h :=
    (mul_comm _ _).trans (Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2) h).symm
  rw [← mul_assoc,hx]
  by_cases he : amp h = 0
  · simp [he]
  rw [Real.sinc_of_ne_zero he,mul_div_cancel₀ _ he]

theorem cool_eq (hh : 0 ≤ h) (b : Bool) (k : V) :
    cool b h k = k + h • coolP h k + signVal b (Real.sqrt h) • coolZ h k := by
  funext i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  cases b <;> fin_cases i <;>
    simp [cool,tilt,cold,coolP,coolZ,signVal,cos_amp hh,sin_amp h,
      Matrix.mulVec,dotProduct,Fin.sum_univ_succ] <;> ring

#print axioms hot_eq
#print axioms cool_eq

end TriPulse
end
end Landau.Sharp
