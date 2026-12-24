module

public import Landau.Paper
public import NewBounds.Growth

@[expose] public section

namespace Landau.Paper
open MeasureTheory Set Dynamics
open scoped ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {d : ℕ} {f : ℝ → V d → ℝ} {f₀ : V d → ℝ} {m s t C : ℝ}

/-- Transfer a static coefficient into physical variables, with all
initial and endpoint assumptions displayed as in the original estimate. -/
theorem with_constant (hd : 2 ≤ d) (hC : 0 < C) (hu : Velocity.Improved.Static d C)
    (h : Solution f f₀) (hm : 0 < m) (hmass : (∫ v, f₀ v) = m)
    (hs : 0 ≤ s) (hst : s < t) :
    let y := scaled m (f s)
    let factor := Real.exp (-2*m*(t-s))
    let cap := ENNReal.ofReal (C/(Real.exp (2*m*(t-s))-1))
    let rhs := if y = ⊤ then cap else
      ENNReal.ofReal (factor*y.toReal / (1+(1-factor)*y.toReal/C))
    scaled m (f t) ≤ rhs ∧ rhs ≤ cap := by
  have hv := (solution_iff hd).mp h
  have hi : (∫ v, f 0 v) = m := (integral_congr_ae h.initial).trans hmass
  have he := Velocity.Improved.weak_solution hu hC hv.toSolution (hi.symm ▸ hm) hs hst.le
  rw [hv.initial_mass,hmass] at he
  have ht := mul_pos hm (sub_pos.mpr hst)
  have hc := extended_cap hC ht (Velocity.perMass m (f s))
  simpa only [scaled,production_eq (h.slices _ hs),production_eq (h.slices _ (hs.trans hst.le)),
    Velocity.perMass,extendedDecayProfile,decayProfile,decayCap ,
    ht,ite_true,mul_assoc] using! And.intro he hc

end
end Landau.Paper
