module
public import Sharp.Slide28Branch
public import Sharp.ShiftIso28Compare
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

namespace Prompt.Slide
open Delta
variable {μ₀ : Measure (Space 3)} {k i j : Fin 3} {T x δ κ : ℝ}

open Landau.Velocity.Walk

theorem slope_lower {F : ℝ → ℝ} (hf : DifferentiableAt ℝ F a)
    (hs : ∀ z, (z-a)*b-(z-a)^2*r ≤ F z-F a) (z : ℝ) :
    (z-a)*deriv F a-(z-a)^2*r ≤ F z-F a := by
  let H : ℝ → ℝ := fun u => F u-F a - ((u-a)*b-(u-a)^2*r)
  have hm : IsLocalMin H a := by
    refine Filter.Eventually.of_forall fun u => ?_
    change H a ≤ H u
    dsimp [H]
    simpa using sub_nonneg.mpr (hs u)
  have hd : HasDerivAt H (deriv F a-b) a := by
    have hi := (hasDerivAt_id' a).sub_const a
    apply ((hf.hasDerivAt.sub_const (F a)).sub
      ((hi.mul_const b).sub ((hi.pow 2).mul_const r))).congr_deriv
    simp
  rw [sub_eq_zero.mp (hm.hasDerivAt_eq_zero hd)]
  exact hs z

theorem support [NeZero d] (hd : 2 ≤ d) {E : Experiment d} {β : ℝ}
    {R : Curve d} {X : ℝ → Records d → Space d} {W : Records d → Space d}
    {F : ℝ → ℝ} (hb : 0 < β)
    (hp : ∀ z, IsProbabilityMeasure (R z)) (hm : ∀ z, SecondMoments (R z))
    (hl : ∀ z, MeasurePreserving (X z) E.P (law (logMix (R z) 1 β)))
    (he : ∀ z, Moving.H (law (logMix (R z) 1 β)) = F z)
    (hv : ∀ p q w, X q w-X p w = (q-p) • W w)
    (hf : DifferentiableAt ℝ F a) (z : ℝ) :
    (z-a)*deriv F a-(z-a)^2*speedSq E.P W/(2*β) ≤ F z-F a := by
  rw [mul_div_assoc]
  apply slope_lower (b:=workPair E.P (logMix (R a) 1 β) (X a) W) hf _ z
  intro u
  have hh := Shift.logMix_path_drop hd β a u hb hp hm X W hv (hl a) (hl u)
  rw [he,he,mul_div_assoc] at hh
  linarith only [hh]

def translated (u : Space d) : Space d ≃ᵐ Space d :=
  (Homeomorph.addRight (-u)).toMeasurableEquiv

theorem translated_iso (u x y : Space d) :
    r2 (translated u x-translated u y) = r2 (x-y) := by
  change r2 (x+(-u)-(y+(-u))) = _
  rw [add_sub_add_right_eq_sub]

theorem shifted_law {β : ℝ} (hb : 0 < β) (hm : SecondMoments μ)
    [IsProbabilityMeasure μ] (u : Space d) :
    IsProbabilityMeasure (μ.map (translated u)) ∧ SecondMoments (μ.map (translated u)) ∧
    MeasurePreserving (translated u) (law (logMix μ 1 β))
      (law (logMix (μ.map (translated u)) 1 β)) ∧
    Moving.H (law (logMix (μ.map (translated u)) 1 β)) = Moving.H (law (logMix μ 1 β)) := by
  have hv : MeasurePreserving (translated u) volume volume :=
    measurePreserving_add_right volume (-u)
  have hp : MeasurePreserving (translated u) μ (μ.map (translated u)) :=
    ⟨(translated u).measurable,rfl⟩
  have hpr : IsProbabilityMeasure (μ.map (translated u)) := by
    constructor
    rw [Measure.map_apply (translated u).measurable MeasurableSet.univ,preimage_univ,measure_univ]
  have hw := Shift.secondMoments_map_iso (J:=translated u) hm (translated_iso u)
  exact ⟨hpr,hw,⟨(translated u).measurable,Shift.logMix_map hb hp hv (translated_iso u)⟩,
    (Shift.smooth_iso hb hm hw hp hv (translated_iso u)).symm⟩

#print axioms support
#print axioms shifted_law

end Prompt.Slide

end Dual

end
end Landau.Sharp
