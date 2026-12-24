module

public import Landau.AtomicResult
public import Landau.FixedTime
public import Landau.StaticClass
public import Landau.ScoreCollision

@[expose] public section

/-! Exact statement at the original mass, including the case of infinite
initial production. The mass is the integral of the given initial datum. -/

namespace Landau.Velocity
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000

variable {d : ℕ} {μ : Measure (Space d)} {ν ξ : Curve d} {t : ℝ}


open Dynamics Atom

variable {f : ℝ → Space d → ℝ} {ρ : Space d → ℝ} {s m : ℝ}

theorem JQHL.InitialValue.initial_mass (h : JQHL.InitialValue f ρ) :
    initialMass f = ∫ v, ρ v :=
  (h.slices 0 le_rfl).mass_eq.trans (integral_congr_ae h.initial)

theorem JQHL.InitialValue.decay_of_static (h : JQHL.InitialValue f ρ)
    (hm : 0 < ∫ v, ρ v) (hS : StaticEstimate d) : SharpDecay f := by
  have hp : 0 < ∫ v, f 0 v := by rwa [integral_congr_ae h.initial]
  exact h.sharp_of_static hp hS

/-- Right hand side of (3a) for a positive mass-weighted elapsed time.
The infinite branch is the limiting value as the initial production grows. -/
def comparison (d : ℕ) (δ : ℝ) (y : ℝ≥0∞) : ℝ≥0∞ :=
  if y = ⊤ then ENNReal.ofReal (128*d / (Real.exp (2*δ)-1))
  else ENNReal.ofReal (Real.exp (-2*δ) * y.toReal /
    (1+(1-Real.exp (-2*δ))*y.toReal/(128*d)))

theorem SharpDecay.comparison_chain (h : SharpDecay f) (hd : 2 ≤ d)
    (hm : 0 < m) (he : initialMass f = m) (hs : 0 ≤ s) (hst : s < t) :
    perMass m (f t) ≤ comparison d (m*(t-s)) (perMass m (f s)) ∧
      comparison d (m*(t-s)) (perMass m (f s)) ≤
        ENNReal.ofReal (128*d / (Real.exp (2*m*(t-s))-1)) := by
  have hp := mul_pos hm (sub_pos.mpr hst)
  have hd' : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hc (x : ℝ≥0∞) :
      comparison d (m*(t-s)) x = extendedDecayProfile (128*d) (m*(t-s)) x := by
    simp only [comparison,extendedDecayProfile,hp,ite_true,decayProfile,decayCap]
  have hr := h.rational hs hst.le
  rw [he] at hr
  rw [hc,mul_assoc (2:ℝ) m]
  exact ⟨hr,extended_cap (by positivity) hp _⟩

theorem SharpDecay.physical (h : SharpDecay f) (hd : 2 ≤ d)
    (hm : 0 < m) (he : initialMass f = m) :
    (∀ s t : ℝ, 0 ≤ s → s ≤ t →
      closedD (f t) ≤ ENNReal.ofReal (Real.exp (-2*m*(t-s))) * closedD (f s)) ∧
    (∀ s t : ℝ, 0 ≤ s → s < t →
      perMass m (f t) ≤ comparison d (m*(t-s)) (perMass m (f s)) ∧
      comparison d (m*(t-s)) (perMass m (f s)) ≤
        ENNReal.ofReal (128*d / (Real.exp (2*m*(t-s))-1))) ∧
    (∀ t : ℝ, 0 < t → closedD (f t) ≠ ⊤) ∧
    (∀ s t : ℝ, 0 ≤ s → s < t → 0 < closedD (f s) →
      closedD (f t) < ENNReal.ofReal (Real.exp (-2*m*(t-s))) * closedD (f s)) ∧
    (∀ s t : ℝ, 0 ≤ s → s < t →
      (closedD (f t) = ENNReal.ofReal (Real.exp (-2*m*(t-s))) * closedD (f s) ↔
        Maxwellian (f s))) := by
  subst m
  exact ⟨fun _ _ => h.exponential,fun _ _ => h.comparison_chain hd hm rfl,
    fun _ => h.finite,fun _ _ => h.strict,fun _ _ => h.equality⟩


end
end Landau.Velocity
