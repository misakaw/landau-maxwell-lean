module

public import SemanticAudit.Clock
public import SemanticAudit.TimePrimitive

@[expose] public section

/-! Checking the passage from an Itô identity to a density solution, with the original time factor. -/

namespace Article
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open Landau

variable {d : ℕ} {f : ℝ → V d → ℝ} {f₀ h k : V d → ℝ} {g : V d → V d}
  {s t m : ℝ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ → Ω → V d}

/-- The exact deterministic consequences used in §8. The stochastic representation
and its Itô identity are explicit premises here. Neither is an assumption of the
decay theorems for arbitrary weak solutions. -/
theorem of_process (hd : 2 ≤ d) (hm : 0 < m) (c : V d)
    (hx : ∀ t : ℝ, 0 ≤ t → AEMeasurable (X t) P)
    (hc : ∀ᵐ w ∂P, ContinuousOn (fun t => X t w) (Ici 0))
    (hi : f 0 =ᵐ[volume] f₀) (ha : ∀ t ∈ Ici (0 : ℝ), Admissible (f t))
    (hj : AEMeasurable (fun p : ℝ × V d => f p.1 p.2)
      (volume.restrict (Ici (0 : ℝ) ×ˢ (univ : Set (V d)))))
    (hE : ∀ t, 0 ≤ t → energy (f t) = energy f₀)
    (hlaw : ∀ t, 0 ≤ t → Velocity.densityMeasure (f t) =
      ENNReal.ofReal m • (P.map (X (speed d m*t))).map (fun x => x+c))
    (hIto : ∀ φ : V d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∀ b, 0 ≤ b →
      IntegrableOn (fun u => (((d:ℝ)-1)/2) * Velocity.collision (P.map (X u)) φ) (Icc 0 b) ∧
      Velocity.pairing (P.map (X b)) φ - Velocity.pairing (P.map (X 0)) φ =
        ∫ u in Icc 0 b, (((d:ℝ)-1)/2) * Velocity.collision (P.map (X u)) φ) :
    Weak f f₀ ∧ mass f₀ = m := by
  let R := Velocity.translation c
  let ν := fun u => P.map (X u)
  have hν (t : ℝ) (ht : 0 ≤ t) : IsProbabilityMeasure (ν t) :=
    (Measure.isProbabilityMeasure_map_iff (hx _ ht)).mpr inferInstance
  have hk := speed_pos hd hm
  have htime : MapsTo (fun t => speed d m*t) (Ici (0:ℝ)) (Ici 0) :=
    fun _ ht => mul_nonneg hk.le ht
  have he (t : ℝ) (ht : 0 ≤ t) : Velocity.densityMeasure (f t) =
      R.image m (ν (speed d m*t)) := hlaw t ht
  have hpair (φ : V d → ℝ) (t : ℝ) (ht : 0 ≤ t) :
      pairing (f t) φ = m * Velocity.pairing (ν (speed d m*t)) (φ ∘ R.act) := by
    rw [pairing, ← (slice (ha t ht)).integral, he t ht]
    exact R.image_pairing hm _ _
  have hmass : mass f₀ = m := by
    let _ := hν 0 le_rfl
    rw [mass, ← integral_congr_ae hi, ← (slice (ha 0 le_rfl)).mass_eq, he 0 le_rfl,
      R.image_mass hm, mul_zero]
    simp [Velocity.mass]
  refine ⟨⟨hi,ha,hj,?_,?_,fun _ hφ hu _ ht => B_absolute (ha _ ht) hφ hu,?_⟩,hmass⟩
  · intro T _
    refine ⟨energy f₀, ?_⟩
    rintro _ ⟨t,ht,rfl⟩
    exact (hE t ht.1).le
  · intro φ hφ hu
    have ht := law_pairing_cont hx hc _ (hφ.comp R.continuous) (R.compact hu)
    have hs := ht.comp (continuous_const.mul continuous_id).continuousOn htime
    exact (continuousOn_const.mul hs).congr fun t ht => hpair φ t ht
  · intro φ hφ hu η hη
    let ψ := φ ∘ R.act
    have hl := law_pairing_cont hx hc ψ (hφ.continuous.comp R.continuous) (R.compact hu)
    have hb := hIto ψ (hφ.comp R.smooth) (R.compact hu)
    have hh : Velocity.TimeEquation (fun u => Velocity.pairing (ν u) ψ)
        (fun u => (((d:ℝ)-1)/2) * Velocity.collision (ν u) ψ) := by
      intro τ hτ
      obtain ⟨hi',he'⟩ := primitive_tests
        (G := fun u => (((d:ℝ)-1)/2) * Velocity.collision (ν u) ψ)
        hl (fun _ hu => (hb _ hu).1) (fun _ hu => (hb _ hu).2)
        τ ⟨hτ.smooth,hτ.compact,hτ.positive⟩
      exact ⟨hi',he'⟩
    have hB (t : ℝ) (ht : 0 ≤ t) :
        m^2 * Velocity.collision (ν (speed d m*t)) ψ = B φ (f t) := by
      let _ := hν _ (htime ht)
      rw [B_measure (ha _ ht), he t ht, R.image_collision hm _ hφ]
    have hv : Velocity.TimeEquation (fun t => pairing (f t) φ) (fun t => B φ (f t)) :=
      (clock_change hd hm hh).congr_on (fun t ht => (hpair φ t ht).symm) hB
    have hh' := hv η ⟨hη.1,hη.2.1,hη.2.2⟩
    exact ⟨hh'.integrable, hh'.value⟩

end
end Article
