module
public import Sharp.BlurPenalty28
public import Sharp.PlaneAxis28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Blur.Plane

open Landau.Dynamics Landau.Velocity.Atom

variable {u δ c B : ℝ} {η : Measure (Space 2)} {j i : Fin 2}


theorem time_lower (t : ℝ) (ht : 0 ≤ t) :
    1-Real.exp (-2*t) ≤ (1+Real.exp (-2*t))*t := by
  let f := fun s : ℝ => s + (1+s)*Real.exp (-2*s)
  have hf (s : ℝ) : HasDerivAt f (1-(1+2*s)*Real.exp (-2*s)) s := by
    apply ((hasDerivAt_id' s).add (((hasDerivAt_id' s).const_add 1).mul
      (((hasDerivAt_id' s).const_mul (-2)).exp))).congr_deriv
    ring
  have hm : Monotone f := by
    apply monotone_of_deriv_nonneg
    · exact fun s => (hf s).differentiableAt
    intro s
    rw [(hf s).deriv,sub_nonneg]
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (2*s))
      (Real.exp_pos (-2*s)).le
    rw [← Real.exp_add,show 2*s + -2*s = 0 by ring,Real.exp_zero] at h
    linarith only [h]
  have h := hm ht
  simp only [f,mul_zero,Real.exp_zero] at h
  linarith only [h]

theorem inv_time (ht : 0 < t) :
    1/(2*t) ≤ 1/(1-Real.exp (-2*t))-1/2 := by
  have hp : 0 < 1-Real.exp (-2*t) := (scale_range ht).1
  have h := time_lower t ht.le
  generalize Real.exp (-2*t) = u at hp h ⊢
  field_simp
  linarith only [h]

def lag (u : ℝ) := 1-u^2
def transverse (u : ℝ) := 1-u^4
def hot (u : ℝ) := 4*u^2/lag u
def cold (u : ℝ) := 4*u^4/transverse u
def heat (u : ℝ) := u/(1-u)
def w (u : ℝ) := u*lag u/2
def v (u : ℝ) := u*(1-u)^2/2
def dw (u : ℝ) := (-u+3*u^3)/2
def dv (u : ℝ) := (-u-3*u^3+4*u^2)/2

def bound (u B W L : ℝ) :=
  u*(1/(1-u)+1/2) - 4*u^2 - 2*B*(-u+2*u^2) + B^2*(u-u^2) +
  2*heat u*(L-B*W)+heat u^2*W

theorem extra_le (ht : 0 < t) (hδ : 0 ≤ δ) (hu : u = Real.exp (-2*t)) {W L : ℝ}
    (hw : sideMix η j i t t = δ*W) (hl : sideHalf η j i t = δ*L) (B : ℝ) :
    extra η δ t j i (heat u) B ≤ δ*bound u B W L := by
  have hk := mul_le_mul_of_nonneg_left (inv_time ht)
    (mul_nonneg hδ (Real.exp_pos (-2*t)).le)
  rw [extra,rotationCost,hw,hl,bound,hu]
  linarith only [hk]

#print axioms inv_time
#print axioms extra_le

end Blur.Plane

end
end Landau.Sharp
