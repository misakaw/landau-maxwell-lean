module
public import Sharp.Reserve28Bound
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

def basalRate (r c H Z B α : ℝ) :=
  2*α*(c*H + r*Z)-2*α^2*H+8*r*c*B-16*r^2*B

def rateBase (μ : Measure (Space d)) (t : ℝ) (i : Fin d) :=
  basalRate (Axial.timeX t) (Axial.r (Axial.timeX t))
    (clockVarHalf μ t i) (changeHalf μ t i) (meanSq μ t i)
    (coef μ t (Axial.timeX t) i)

theorem base_deriv (hd : 2 ≤ d) (hs : Standard μ) (ht : 0 < t) (i : Fin d) :
    HasDerivAt (fun s => base μ s i) (rateBase μ t i) t := by
  have hv := clockVar_pos hd hs ht i
  have hx := Axial.timeX_deriv t
  have ha := ((hx.mul (half_deriv μ t i)).div (clockVar_deriv μ t i) hv.ne')
  apply (((ha.pow 2).mul (clockVar_deriv μ t i)).add
    (((hx.pow 2).const_mul 4).mul (mean_deriv μ t i))).congr_deriv
  unfold rateBase basalRate coef
  simp only [Pi.pow_apply,Pi.div_apply,Pi.mul_apply]
  ring_nf
  field_simp
  ring

theorem base_cont (hd : 2 ≤ d) (hs : Standard μ) (T : ℝ) (i : Fin d) :
    ContinuousOn (fun t => base μ t i) (Icc 0 T) := by
  intro s hx
  rcases hx.1.eq_or_lt with h|h
  · subst s
    change Tendsto _ _ (𝓝 (base μ 0 i))
    rw [base_zero]
    have hz := (clockVar_deriv μ 0 i).continuousAt.tendsto.add
      ((((Axial.timeX_deriv 0).continuousAt.tendsto.pow 2).const_mul 4).mul
        (mean_deriv μ 0 i).continuousAt.tendsto)
    have he : Axial.timeX 0 = 0 := by simp [Axial.timeX]
    simp only [var_zero,he,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_mul,add_zero] at hz
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (hz.mono_left nhdsWithin_le_nhds)
      (mem_of_superset self_mem_nhdsWithin fun t ht => (base_range hd hs ht.1 i).1)
      (mem_of_superset self_mem_nhdsWithin fun t ht => (base_range hd hs ht.1 i).2)
  exact (base_deriv hd hs h i).continuousAt.continuousWithinAt

#print axioms base_deriv
#print axioms base_cont

end Dual

end
end Landau.Sharp
