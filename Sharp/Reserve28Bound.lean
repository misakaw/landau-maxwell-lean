module
public import Sharp.Reserve28Base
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

theorem var_zero (μ : Measure (Space d)) (i : Fin d) : clockVar μ 0 i = 0 := by
  simp only [clockVar,clockTemp,thermalFactor,mul_zero,Real.exp_zero,one_mul,one_pow]
  ring

theorem half_le_var (hd : 2 ≤ d) (hs : Standard μ) (ht : 0 ≤ t) (i : Fin d) :
    t * clockVarHalf μ t i ≤ clockVar μ t i := by
  let F := fun s => clockVar μ s i - s*clockVarHalf μ s i
  have he (s : ℝ) : HasDerivAt F (clockVarHalf μ s i-s*changeHalf μ s i) s := by
    apply ((clockVar_deriv μ s i).sub ((hasDerivAt_id' s).mul (half_deriv μ s i))).congr_deriv
    ring
  have h := Scheme.rise (f:=F) ht
    (fun s _ => (he s).continuousAt.continuousWithinAt)
    (fun s h => ⟨_,he s,sub_nonneg.mpr (half_bound hd hs h.1.le i).2⟩)
  simp only [F,var_zero,zero_mul,sub_zero] at h
  exact sub_nonneg.mp h

theorem coef_range (hd : 2 ≤ d) (hs : Standard μ) (ht : 0 ≤ t) (i : Fin d) :
    coef μ t (Axial.timeX t) i ∈ Icc (0:ℝ) 1 := by
  rcases ht.eq_or_lt with h|h
  · subst t
    simp [coef,Axial.timeX]
  have hv := clockVar_pos hd hs h i
  have hx : Axial.timeX t ≤ t := by
    unfold Axial.timeX
    linarith only [Real.add_one_le_exp (-t)]
  have hy := (half_bound hd hs ht i).1
  exact ⟨div_nonneg (mul_nonneg (Axial.timeX_pos h).le hy) hv.le,
    (div_le_iff₀ hv).mpr ((mul_le_mul_of_nonneg_right hx hy).trans
      ((half_le_var hd hs ht i).trans (one_mul _).symm.le))⟩

def base (μ : Measure (Space d)) (t : ℝ) := floorCost μ t (Axial.timeX t)

theorem base_zero (μ : Measure (Space d)) (i : Fin d) : base μ 0 i = 0 := by
  simp [base,floorCost,var_zero,Axial.timeX]

theorem base_range (hd : 2 ≤ d) (hs : Standard μ) (ht : 0 ≤ t) (i : Fin d) :
    0 ≤ base μ t i ∧
    base μ t i ≤ clockVar μ t i + 4*(Axial.timeX t)^2*meanSq μ t i := by
  have hv : 0 ≤ clockVar μ t i :=
    (mul_nonneg ht (half_bound hd hs ht i).1).trans (half_le_var hd hs ht i)
  have hb : 0 ≤ meanSq μ t i := mul_nonneg (sq_nonneg _) (hs.diag_nonneg i)
  have ha := coef_range hd hs ht i
  unfold base floorCost
  exact ⟨by positivity,add_le_add (mul_le_of_le_one_left hv
    (pow_le_one₀ ha.1 ha.2)) le_rfl⟩

#print axioms half_le_var
#print axioms base_range

end Dual

end
end Landau.Sharp
