module

public import Landau.Evolution
public import Landau.PlaneReduction

@[expose] public section

/-! Application of the static estimate at almost every regular time. -/

namespace Landau.Velocity
open MeasureTheory Set Filter Topology Dynamics
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000

def StaticEstimate (d : ℕ) : Prop :=
  ∀ {u : Space d → ℝ}, IsProbabilityMeasure (law u) → Regular u →
    (∑ i, temp u i = (d:ℝ)) →
    phi u (diffusion u) (order d) + 2 * production u (diffusion u) (order d)
      + 2 * production u (diffusion u) (order d) ^ 2 / (128*(d:ℝ)) ≤ 0

def PlanarSpectralEstimate : Prop :=
  ∀ (i j : Fin 2), i ≠ j → ∀ (g : Space 2 → ℝ), FourierDomain i j g → FourierBound i j g

theorem planar_static (hs : PlanarSpectralEstimate) : StaticEstimate 2 := by
  intro u hp hr ht
  norm_num only [Nat.cast_ofNat] at ht
  norm_num [order]
  obtain ⟨i,j,hij,hj⟩ : ∃ i j : Fin 2, i ≠ j ∧ temp u j ≤ 1 := by
    by_cases hc : temp u 1 ≤ 1
    · exact ⟨0,1,by decide,hc⟩
    · rw [Planar.sum_axes (show (0:Fin 2) ≠ 1 by decide)] at ht
      exact ⟨1,0,by decide,by linarith⟩
  have h₀ := Planar.planar_estimate hij hr ht hj (hs i j hij _ (hr.root_domain i j))
  linarith only [h₀,sq_nonneg ((1-temp u j)/temp u j)]

theorem SmoothedFlow.decay {d : ℕ} {M : ℝ → Fin d → ℝ} {U : Path d} {a b : ℝ}
    (h : SmoothedFlow M U a b) (hab : a ≤ b) (hs : StaticEstimate d) :
    along M U b ≤ decayProfile (128*(d:ℝ)) (b-a) (along M U a) := by
  have hd : (2:ℝ) ≤ d := by exact_mod_cast h.dim
  have hC : 0 < 128*(d:ℝ) := by linarith
  have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr (h.rate_integrable hab)
  refine integrated_balance_decay hab hC (along M U) (rate M U) hi
    (fun x hx => h.balance hx) (fun x hx => h.nonneg hx) ?_
  rw [← ae_restrict_iff' measurableSet_Icc]
  filter_upwards [h.regular_ae hab,ae_restrict_mem measurableSet_Icc] with t hr ht
  unfold rate along
  rw [h.diffusion_eq t ht]
  exact hs (h.probability t ht) hr (h.trace t ht)

end
end Landau.Velocity
