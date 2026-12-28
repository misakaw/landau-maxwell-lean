module
public import Sharp.Weight28Clock
public import Sharp.Energy28Project
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Dual

open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

variable {n m l : ℕ} {f g : Space d → ℝ} {i j : Fin d}

def changeHalf (μ : Measure (Space d)) (t : ℝ) (i : Fin d) :=
  -relaxationRate d*(clockVarHalf μ t i - 2*meanSq μ t i) - 8*meanSq μ t i

theorem mean_deriv (μ : Measure (Space d)) (t : ℝ) (i : Fin d) :
    HasDerivAt (fun s => meanSq μ s i) (-4*meanSq μ t i) t := by
  apply (((((hasDerivAt_id' t).const_mul (-2)).exp).pow 2).mul_const
    (Velocity.diagonal μ i)).congr_deriv
  unfold meanSq
  ring

theorem half_deriv (μ : Measure (Space d)) (t : ℝ) (i : Fin d) :
    HasDerivAt (fun s => clockVarHalf μ s i) (changeHalf μ t i) t := by
  have hT := ((((hasDerivAt_id' t).const_mul (-relaxationRate d)).exp).mul_const
    (Velocity.diagonal μ i-1)).const_add 1
  have hx : (fun s => clockVarHalf μ s i) =
      fun s => relaxationRate d * (1-clockTemp μ s i)/2 + 2*meanSq μ s i := by
    funext s
    unfold clockVarHalf meanSq
    ring
  rw [hx]
  apply (((((hT.const_sub 1).const_mul (relaxationRate d)).div_const 2)).add
    ((mean_deriv μ t i).const_mul 2)).congr_deriv
  unfold changeHalf clockVarHalf meanSq clockTemp thermalFactor
  ring

theorem half_split (hd : 2 ≤ d) (μ : Measure (Space d)) (t : ℝ) (i : Fin d) :
    clockVarHalf μ t i =
      2*thermalFactor d t*(diffusivity μ i +
        Velocity.diagonal μ i*(Real.exp ((relaxationRate d - 4)*t)-1)) := by
  have he : Real.exp (-2*t)^2 = thermalFactor d t*Real.exp ((relaxationRate d-4)*t) := by
    rw [sq,thermalFactor,← Real.exp_add,← Real.exp_add]
    congr 1
    ring
  unfold clockVarHalf clockTemp
  rw [he]
  have hq := order_pos hd
  unfold relaxationRate diffusivity
  field_simp
  have he' : (d:ℝ) = order d + 1 := by unfold order;ring
  rw [he']
  ring

theorem half_bound (hd : 2 ≤ d) (hs : Standard μ) (ht : 0 ≤ t) (i : Fin d) :
    0 ≤ clockVarHalf μ t i ∧ t*changeHalf μ t i ≤ clockVarHalf μ t i := by
  have hq := order_pos hd
  have hl : 0 ≤ relaxationRate d-4 := by
    unfold relaxationRate
    rw [sub_nonneg,le_div_iff₀ hq]
    unfold order
    linarith
  have ha : (relaxationRate d-4)*t ≤ Real.exp ((relaxationRate d-4)*t)-1 := by
    linarith only [Real.add_one_le_exp ((relaxationRate d-4)*t)]
  have hR := thermalFactor_pos d t
  have hy := hs.diag_nonneg i
  have hh : 2*thermalFactor d t*Velocity.diagonal μ i*((relaxationRate d-4)*t) ≤
      clockVarHalf μ t i := by
    rw [half_split hd]
    linarith only [mul_le_mul_of_nonneg_left ha (by positivity :
      0 ≤ 2*thermalFactor d t*Velocity.diagonal μ i),
      mul_nonneg hR.le (hs.diffusivity_nonneg hd i)]
  have hp := (show 0 ≤ 2*thermalFactor d t*Velocity.diagonal μ i*((relaxationRate d-4)*t)
    by positivity).trans hh
  refine ⟨hp,?_⟩
  have hm : -2*thermalFactor d t*Velocity.diagonal μ i ≤
      clockVarHalf μ t i - 2*meanSq μ t i := by
    have he : clockVarHalf μ t i - 2*meanSq μ t i =
        2*thermalFactor d t*(diffusivity μ i - Velocity.diagonal μ i) := by
      have he' : (d:ℝ) = order d + 1 := by unfold order;ring
      unfold clockVarHalf clockTemp meanSq relaxationRate diffusivity
      field_simp
      rw [he']
      ring
    rw [he]
    linarith only [mul_nonneg hR.le (hs.diffusivity_nonneg hd i)]
  unfold changeHalf
  linarith only [hh,mul_nonneg ht hp,mul_le_mul_of_nonneg_left hm (mul_nonneg hl ht)]

#print axioms half_deriv
#print axioms half_bound

end Dual

end
end Landau.Sharp
