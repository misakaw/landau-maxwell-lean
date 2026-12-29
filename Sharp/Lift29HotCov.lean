module
public import Sharp.Lift29HotMean
public import Landau.LinearMoments
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096

namespace Dual
open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

namespace SplitHeat
namespace Hot
open Turn
variable {d n m : ℕ} {x z M p : Space d} {f g : Scalar d} {i j k : Fin d}
  {ν : Curve d} {μ : Measure (Space d)} {t s a b T r P l c v u : ℝ}

variable {M' : ℝ → Space d} {W V : ℝ → Form d} {F : ℝ → Scalar d}

theorem exp_pair (s : ℝ) : Real.exp (2*s)*Real.exp (-2*s) = 1 := by
  rw [← Real.exp_add,show 2*s + -2*s = 0 by ring,Real.exp_zero]

theorem first_rate (h : Equation W M' ν k (fun _ => arm k x) 0 T)
    (hd : 2 ≤ d) (hν : Law M' ν) (ht : t ∈ Ioc 0 T)
    (hm : ∀ i, firstMoment (ν t) i = Real.exp (-2*t)*x i) :
    HasDerivAt (fun s => W s (fun v => v k))
      ((-2)*W t (fun v => v k) + Real.exp (-2*t)*transverse k x) t := by
  obtain ⟨V,hv,hr⟩ := h.evolution t ht
  have hy := hv (Poly.variable k)
  have he : Velocity.backward (M' t) (fun v => v k) = fun v => -2*v k :=
    funext (LinearMoments.backward_coordinate hd (M' t) k)
  rw [hr (Poly.variable k),he,form_mul,Pi.zero_apply,zero_mul,add_zero,
    arm_twist (fun i => hν.integrable (Poly.variable i) _ ht.1.le) hm] at hy
  exact hy

theorem Equation.first (h : Equation W M' ν k (fun _ => arm k x) 0 T)
    (hd : 2 ≤ d) (hν : Law M' ν) (ht : t ∈ Icc 0 T)
    (hm : ∀ s ∈ Icc 0 T, ∀ i, firstMoment (ν s) i = Real.exp (-2*s)*x i) :
    W t (fun v => v k) = t*Real.exp (-2*t)*transverse k x := by
  let f : ℝ → ℝ := fun s => Real.exp (2*s)*W s (fun v => v k) - s*transverse k x
  have hc : ContinuousOn f (Icc 0 T) :=
    ((show ContinuousOn (fun s => Real.exp (2*s)) (Icc 0 T) by fun_prop).mul
      (h.cont (Poly.variable k))).sub (continuousOn_id.mul continuousOn_const)
  have hh : f t = f 0 := by
    apply stationary ht.1 (hc.mono (Icc_subset_Icc le_rfl ht.2))
    intro s hs
    have hu : s ∈ Ioc 0 T := ⟨hs.1,hs.2.le.trans ht.2⟩
    have he := first_rate h hd hν hu (hm s (Ioc_subset_Icc_self hu))
    apply (((((hasDerivAt_id' s).const_mul 2).exp).mul he).sub
      ((hasDerivAt_id' s).mul_const (transverse k x))).congr_deriv
    linear_combination transverse k x * exp_pair s
  have hb : f 0 = 0 := by simp [f,h.start]
  have he : Real.exp (2*t)*W t (fun v => v k) = t*transverse k x :=
    sub_eq_zero.mp (hh.trans hb)
  apply mul_left_cancel₀ (Real.exp_pos (2*t)).ne'
  rw [he]
  linear_combination -t*transverse k x * exp_pair t

#print axioms Equation.first

end Hot
end SplitHeat
end Dual
end
end Landau.Sharp
