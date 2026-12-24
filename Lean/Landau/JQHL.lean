module

public import Landau.JQHLSlice

@[expose] public section

/-!
# Weak solutions written with Lebesgue integrals

The compact velocity tests, the time derivative on test functions, and
the absolute convergence requirements are explicit here. All the estimates
are insensitive to the choice of a representative on every time slice.
-/

namespace Landau.Velocity.JQHL
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000

variable {d : ℕ} {ρ σ : Space d → ℝ} {f : ℝ → Space d → ℝ}

/-- The weak equation and slice assumptions suffice for the decay result. -/
structure Solution (f : ℝ → Space d → ℝ) : Prop where
  dim : 2 ≤ d
  slices : ∀ t, 0 ≤ t → Slice (f t)
  bounded : ∀ b : ℝ, 0 ≤ b → ∃ C : ℝ, ∀ t ∈ Icc 0 b, (∫ v, f t v * r2 v) ≤ C
  cont : ∀ φ : Space d → ℝ, Continuous φ → HasCompactSupport φ →
    ContinuousOn (fun t => ∫ v, f t v * φ v) (Ici 0)
  absolute : ∀ φ : Space d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    ∀ t, 0 ≤ t → Integrable (integrand (f t) φ)
  equation : ∀ φ : Space d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    ∀ η : ℝ → ℝ, TimeTest η → Mean (volume.restrict (Ici (0:ℝ))) 0
      (fun t => deriv η t * (∫ v, f t v * φ v) + η t * ∫ p, integrand (f t) φ p)

/-- Full initial-value convention including joint measurability up to null sets. -/
structure InitialValue (f : ℝ → Space d → ℝ) (ρ : Space d → ℝ) : Prop extends Solution f where
  initial : f 0 =ᵐ[volume] ρ
  joint : AEMeasurable (Function.uncurry f) ((volume.restrict (Ici (0:ℝ))).prod volume)

def positivePart (f : ℝ → Space d → ℝ) (t : ℝ) := rep (f t)

theorem Solution.weak (h : Solution f) : Weak (densityPath f) where
  dim := h.dim
  finite t ht := (h.slices t ht).finite
  second t ht := (h.slices t ht).second
  bounded b hb := by
    obtain ⟨C,hC⟩ := h.bounded b hb
    refine ⟨C,fun t ht => ?_⟩
    rw [densityPath,(h.slices t ht.1).integral]
    exact hC t ht
  cont φ hc hk := (h.cont φ hc hk).congr fun t ht => (h.slices t ht).integral φ
  absolute φ hp hk t ht :=
    ((h.slices t ht).collision_integrable φ).mpr (h.absolute φ hp hk t ht)
  equation φ hp hk := by
    have he : TimeEquation (fun t => ∫ v, f t v * φ v) (fun t => ∫ p, integrand (f t) φ p) :=
      h.equation φ hp hk
    exact he.congr_on (fun t ht => ((h.slices t ht).integral φ).symm)
      (fun t ht => ((h.slices t ht).collision_eq φ).symm)

theorem rep_measure (ρ : Space d → ℝ) : densityMeasure (rep ρ) = densityMeasure ρ := by
  apply withDensity_congr_ae
  refine ae_of_all _ fun v => ?_
  simp [rep,ENNReal.ofReal_max]

theorem Solution.asDensity (h : Solution f) (hm : 0 < ∫ v, f 0 v) :
    DensitySolution (positivePart f) where
  slices t ht := (h.slices t ht).representative
  weakEq := by
    have he : densityPath (positivePart f) = densityPath f := funext fun _ => rep_measure _
    rw [he]
    exact h.weak
  positive := by rw [positivePart,rep_measure,(h.slices 0 le_rfl).mass_eq]; exact hm

theorem Solution.mass_eq (h : Solution f) {t : ℝ} (ht : 0 ≤ t) :
    (∫ v, f t v) = ∫ v, f 0 v := by
  rw [← (h.slices t ht).mass_eq,← (h.slices 0 le_rfl).mass_eq]
  exact h.weak.mass_eq ht

theorem Solution.energy_eq (h : Solution f) {t : ℝ} (ht : 0 ≤ t) :
    closedF (f t) = closedD (f t) + ENNReal.ofReal (d * (∫ v, f 0 v)^2) := by
  rw [(h.slices t ht).energy_eq h.dim,h.mass_eq ht]

theorem maxwellian_congr (he : ρ =ᵐ[volume] σ) : Maxwellian ρ ↔ Maxwellian σ := by
  exact ⟨fun ⟨m,T,c,hm,hT,hu⟩ => ⟨m,T,c,hm,hT,he.symm.trans hu⟩,
    fun ⟨m,T,c,hm,hT,hu⟩ => ⟨m,T,c,hm,hT,he.trans hu⟩⟩

theorem sharp_congr {g : ℝ → Space d → ℝ} (h : SharpDecay g)
    (he : ∀ t, 0 ≤ t → g t =ᵐ[volume] f t) : SharpDecay f := by
  have hm : initialMass g = initialMass f := by
    rw [initialMass,initialMass,densityMeasure_congr (he 0 le_rfl)]
  have hd := fun t ht => closedD_congr (he t ht)
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro a b ha hab
    rw [← hm,← hd _ ha,← hd _ (ha.trans hab)]
    exact h.exponential ha hab
  · intro a b ha hab
    unfold perMass
    rw [← hm,← hd _ ha,← hd _ (ha.trans hab)]
    exact h.rational ha hab
  · intro a b ha hab
    unfold perMass
    rw [← hm,← hd _ (ha.trans hab.le)]
    exact h.cap ha hab
  · intro b hb
    rw [← hd _ hb.le]
    exact h.finite hb
  · intro a b ha hab
    rw [← hm,← hd _ ha,← hd _ (ha.trans hab.le)]
    exact h.strict ha hab
  intro a b ha hab
  rw [← hm,← hd _ ha,← hd _ (ha.trans hab.le),← maxwellian_congr (he _ ha)]
  exact h.equality ha hab

theorem Solution.sharp_of_static (h : Solution f) (hm : 0 < ∫ v, f 0 v) (hs : StaticEstimate d) :
    SharpDecay f :=
  sharp_congr ((h.asDensity hm).sharp_of_static hs) (fun t ht => (h.slices t ht).ae)

end
end Landau.Velocity.JQHL
