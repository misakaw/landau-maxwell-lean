module

public import Landau.HighMoments
public import Landau.EndpointLimit
public import Landau.Maxwellian
public import Landau.Sharpness

@[expose] public section

/-!
# The sharp estimate, reduced only to the static inequality of the given dimension

The input is the weak collision equation for densities with locally bounded
second moment, at their original mass, drift velocity and energy. In particular
the s = 0 endpoint may have infinite Fisher cost.
-/

namespace Landau.Velocity
open MeasureTheory Dynamics
open scoped ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {d : ℕ} {f : ℝ → Space d → ℝ} {a b : ℝ}

structure SharpDecay (f : ℝ → Space d → ℝ) : Prop where
  exponential : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b →
    closedD (f b) ≤ ENNReal.ofReal (Real.exp (-2 * initialMass f * (b-a))) * closedD (f a)
  rational : RationalEstimate f
  cap : ∀ {a b : ℝ}, 0 ≤ a → a < b →
    perMass (initialMass f) (f b) ≤ ENNReal.ofReal
      (128*d / (Real.exp (2 * initialMass f * (b-a)) - 1))
  finite : ∀ {b : ℝ}, 0 < b → closedD (f b) ≠ ⊤
  strict : ∀ {a b : ℝ}, 0 ≤ a → a < b → 0 < closedD (f a) →
    closedD (f b) < ENNReal.ofReal (Real.exp (-2 * initialMass f * (b-a))) * closedD (f a)
  equality : ∀ {a b : ℝ}, 0 ≤ a → a < b →
    (closedD (f b) = ENNReal.ofReal (Real.exp (-2 * initialMass f * (b-a))) * closedD (f a) ↔
      Maxwellian (f a))

theorem DensitySolution.sharp_of_static (h : DensitySolution f) (hs : StaticEstimate d) :
    SharpDecay f := by
  have hr : RationalEstimate f := by
    apply h.rational_from_normal
    intro g hg h₀ a b ha hab
    exact (hg.weakEq.momentFlow h₀).decay hs ha hab (hg.slices _ ha)
      (hg.slices _ (ha.trans hab.le)) rfl rfl
  refine ⟨fun {_ _} => hr.exponential h,hr,fun {_ _} => hr.cap h,fun {_} => hr.finite h,
    fun {_ _} => hr.strict h,?_⟩
  intro a b ha hab
  apply hr.equality_iff h ha hab
  change 0 < mass (densityPath f a)
  rw [h.weakEq.mass_eq ha]
  exact h.positive

theorem DensitySolution.sharp_high (h : DensitySolution f) (hd : 3 ≤ d) : SharpDecay f :=
  h.sharp_of_static (high_static_estimate hd)

end
end Landau.Velocity
