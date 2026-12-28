module
public import Sharp.Pivot28Cloud
public import Sharp.Pivot28Scalar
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

namespace Prompt.Pivot
open Delta
variable {μ₀ : Measure (Space 3)} {k i j : Fin 3} {T x δ κ : ℝ}

open Landau.Velocity.Walk Landau.Paper.TwoBeamAudit
variable {ι : Type} [Fintype ι] {C : Cloud ι 3} {ξ : Curve 3}

def scale (t : ℝ) := Axial.timeX t*(2-Axial.timeX t)
def tilt (t δ : ℝ) := envelope (scale t) δ (δ/scale t)

theorem scale_eq (t : ℝ) : scale t = 1-Real.exp (-2*t) := by
  rw [show -2*t = -t + -t by ring,Real.exp_add,scale,Axial.timeX]
  ring

theorem scale_pos (ht : 0 < t) : 0 < scale t := by
  rw [scale_eq]
  exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith only [ht]))

theorem tilt_le (ht : 0 < t) (hs : Boost.inside t δ) :
    tilt t δ ≤ threshold t δ := by
  let x := Axial.timeX t
  have hr := range_of_inside ht hs
  have hx : 0 < x := hr.pos
  have hy : 0 < 2-x := by linarith only [show x ≤ 1/39 from hr.hi]
  have hh : δ/(x*(2-x))*(2-x)=δ/x := by field_simp
  have h := hr.envelope_le hh
  rw [show Axial.timeX t*(δ/Axial.timeX t) = δ from mul_div_cancel₀ δ hx.ne'] at h
  exact h

theorem cap (hv : MomentFlow ξ) (he : ξ 0 = C.start) (ht : 0 < t)
    (hm : MinDiffusion C.start (diffusivity C.start k))
    (hs : Boost.inside t (diffusivity C.start k))
    (hg : deriv (Shift.cloudEnergy C k t) 1 ≤ tilt t (diffusivity C.start k)) :
    ScaledD ξ t ≤ 4 :=
  cloud hv he ht hm hs (hg.trans (tilt_le ht hs))

/-- A sufficient derivative test, restricted to actual finite clouds. -/
def Test : Prop :=
  ∀ m : ℕ, m ≤ 10 → ∀ (A : Cloud (Fin m) 3) (k : Fin 3) (t : ℝ),
    Standard A.start → MinDiffusion A.start (diffusivity A.start k) →
    0 < t → Boost.inside t (diffusivity A.start k) →
    deriv (Shift.cloudEnergy A k t) 1 ≤ tilt t (diffusivity A.start k)

theorem sharp_of_test (h : Test) : Twin.bestConstant 3 = 4 := by
  obtain ⟨a,b,ha,_,hw⟩ := Boost.counterexample_iff
  have hl := (Twin.proposition_eight Early.h3).1
  norm_num at hl
  apply le_antisymm _ hl
  by_contra! he
  obtain ⟨E,_,_,_⟩ := universal_realization Early.h3
  obtain ⟨m,hc,A,k,t,hn,hm,_,ht,hs,hbad⟩ := (hw E).mp he
  obtain ⟨hv,hu⟩ := E.velocity_solution hn Early.h3
  have ht' := ha.trans ht
  exact hbad.not_ge (cap hv hu ht' hm hs (h _ hc _ _ _ hn hm ht' hs))

theorem original_of_test (h : Test) :
    ∀ f : ℝ → Space 3 → ℝ, testData f → ∀ t : ℝ, 0 < t →
      ENNReal.ofReal (Real.exp (2*t)-1)*Paper.production (f t) ≤ 4 := by
  obtain ⟨_,_,_,_,_,_,hh,hf,_⟩ := Boost.reduction
  exact hf.mpr (hh.mp (sharp_of_test h))

#print axioms tilt_le
#print axioms cap
#print axioms sharp_of_test
#print axioms original_of_test

end Prompt.Pivot

end Dual

end
end Landau.Sharp
