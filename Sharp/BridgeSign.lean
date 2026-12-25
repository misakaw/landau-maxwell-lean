module
public import Sharp.BridgeAverage
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval
open Landau.Dynamics
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000



variable {d : ℕ} {g : ℝ → ℝ → ℝ}

def bridgeFunctional (g : ℝ → ℝ → ℝ) (v : Space d) (a : ℝ) :=
  ∫ w, bridgeTerm g v a w

theorem bridge_mono (hg : DiminishingGain g) (v : Space d)
    (hi : ∀ a : ℝ, Integrable (bridgeTerm g v a)) :
    MonotoneOn (bridgeFunctional g v) (Ici 0) :=
  fun _ ha _ _ hb => bridge_average hg v ha hb (hi _) (hi _)

theorem bridge_flip (g : ℝ → ℝ → ℝ) (v : Space d) (a : ℝ) :
    bridgeFunctional g (-v) a = bridgeFunctional g v (-a) := by
  simp [bridgeFunctional,bridgeTerm]

theorem bridge_sign (hg : DiminishingGain g) (v : Space d)
    (hi : ∀ a : ℝ, Integrable (bridgeTerm g v a)) (a : ℝ) :
    0 ≤ a * deriv (bridgeFunctional g v) a := by
  have h₁ := bridge_mono hg v hi
  have h₂ : AntitoneOn (bridgeFunctional g v) (Iic 0) := by
    intro r _ s hs hrs
    rw [← neg_neg s,← neg_neg r,← bridge_flip g v (-s),← bridge_flip g v (-r)]
    exact bridge_mono hg (-v) (fun a => by
      rw [show bridgeTerm g (-v) a = bridgeTerm g v (-a) by funext w; simp [bridgeTerm] ]
      exact hi (-a))
      (neg_nonneg.mpr hs) (neg_nonneg.mpr (hrs.trans hs)) (neg_le_neg hrs)
  rcases lt_trichotomy a 0 with h|h|h
  · apply mul_nonneg_of_nonpos_of_nonpos h.le
    rw [← derivWithin_of_mem_nhds (Iic_mem_nhds h)]
    exact h₂.derivWithin_nonpos
  · simp [h]
  apply mul_nonneg h.le
  rw [← derivWithin_of_mem_nhds (Ici_mem_nhds h)]
  exact h₁.derivWithin_nonneg

#print axioms bridge_sign

end
end Landau.Sharp
