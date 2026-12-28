module
public import Sharp.TriMoment28Beam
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

def turnX (a p r : ℝ) := Real.cos a*p - Real.sin a*r
def turnY (a p r : ℝ) := Real.sin a*p + Real.cos a*r

theorem twist_eq (a p r : ℝ) :
    cold a *ᵥ label p r = label (turnX a p r) (turnY a p r) := by
  funext i
  fin_cases i <;>
    simp [label,cold,turnX,turnY,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]
  ring

theorem twist_length (a p r : ℝ) :
    turnX a p r ^ 2 + turnY a p r ^ 2 = p^2+r^2 := by
  simpa only [twist_eq,label_size] using length_cold a (label p r)

variable {x d : ℝ} {F : ℝ → ℝ}

theorem deriv_first (hF : HasDerivAt F d x) (p r : ℝ) :
    HasDerivAt (fun u => turnX (F u) p r) (-(d * turnY (F x) p r)) x := by
  apply ((hF.cos.mul_const p).sub (hF.sin.mul_const r)).congr_deriv
  unfold turnY
  ring

theorem deriv_second (hF : HasDerivAt F d x) (p r : ℝ) :
    HasDerivAt (fun u => turnY (F u) p r) (d * turnX (F x) p r) x := by
  apply ((hF.sin.mul_const p).add (hF.cos.mul_const r)).congr_deriv
  unfold turnX
  ring

theorem twist_perp (a p r : ℝ) :
    turnX a (-r) p = -turnY a p r ∧ turnY a (-r) p = turnX a p r := by
  unfold turnX turnY
  constructor <;> ring

variable {N : ℕ}

def turned (q : ℝ) (N : ℕ) (p r a : ℝ) := ray q N (turnX a p r) (turnY a p r)

theorem turn_deriv (q : ℝ) (N : ℕ) (p r : ℝ) (σ : Pattern N) (j : Fin 3)
    (hF : HasDerivAt F d x) :
    HasDerivAt (fun u => turned q N p r (F u) σ j)
      (d * turned q N (-r) p (F x) σ j) x := by
  have ha := deriv_first hF p r
  have hb := deriv_second hF p r
  apply ((ha.mul_const (rayMean q N 1 σ j)).add (hb.mul_const (rayMean q N 2 σ j))).congr_deriv
  simp only [turned,(twist_perp _ _ _).1,(twist_perp _ _ _).2,ray,combine,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem Ready.turned_fourth (h : Ready q N) (p r a : ℝ) :
    uniform (fun σ => (turned q N p r a σ 0)^4) ≤ 3*((p^2+r^2)/2)^2 := by
  simpa only [turned,twist_length] using h.ray_fourth (turnX a p r) (turnY a p r)

theorem Ready.turned_second (h : Ready q N) (p r a : ℝ) :
    uniform (fun σ => (turned q N p r a σ 0)^2) ≤ (p^2+r^2)/2 := by
  simpa only [turned,twist_length] using h.ray_second (turnX a p r) (turnY a p r)

theorem Ready.turned_angle (h : Ready q N) (p r a : ℝ) :
    uniform (fun σ => bill (metric q N σ) (turned q N p r a σ)) ≤ 5/3*((p^2+r^2)/2) := by
  simpa only [turned,twist_length] using h.turn_bound (turnX a p r) (turnY a p r)

end Rotation

#print axioms Rotation.turn_deriv
#print axioms Rotation.Ready.turned_angle

end
end Landau.Sharp.TriMoment
