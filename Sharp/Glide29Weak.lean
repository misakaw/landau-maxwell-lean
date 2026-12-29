module
public import Sharp.MovingStrong28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Glide
variable {d : ℕ}

open Landau.Velocity.LocalLimit
variable {f g b a p q : Space d → ℝ} {c h t K : ℝ} {k : Fin d}
open Landau.Velocity.Atom Landau.Velocity.Walk
variable {F : ℕ → Space d → ℝ} {ρ : ℕ → Measure (Space d)} {C M : ℝ}

variable {μ : Measure (Space d)}

theorem from_weak [IsProbabilityMeasure μ] (hd : 2 ≤ d)
    (hg : Density g) (hg' : μ = densityMeasure g)
    (ht : ∀ φ : Space d → ℝ, Continuous φ → HasCompactSupport φ →
      Tendsto (fun n => pairing (ρ n) φ) atTop (𝓝 (pairing μ φ)))
    (hb : ∀ᶠ n in atTop, ρ n = densityMeasure (F n) ∧ BVBound (F n) C)
    (hm : ∀ᶠ n in atTop, Integrable weight (ρ n) ∧ (∫ x, weight x ∂ρ n) ≤ M) :
    Tendsto (fun n => gap (F n) g) atTop (𝓝 0) := by
  have hx : ∀ φ : Space d → ℝ, Continuous φ → HasCompactSupport φ →
      Tendsto (fun n => ∫ x, F n x * φ x) atTop (𝓝 (pairing μ φ)) := by
    intro φ hφ hk
    refine (ht φ hφ hk).congr' ?_
    filter_upwards [hb] with n hn
    rw [pairing,hn.1,hn.2.toDensity.integral_formula]
  have hdens : ∀ᶠ n in atTop, Density (F n) ∧ Measurable (F n) ∧ (∫ x, F n x) ≤ 1 ∧
      Approximated (F n) C := by
    filter_upwards [hb] with n h
    refine ⟨h.2.toDensity,h.2.smooth.continuous.measurable,h.2.unit,
      (fun _ => F n),fun _ => h.2,?_⟩
    simpa only [LocalLimit.gap,sub_self,abs_zero,integral_zero] using
      (tendsto_const_nhds (x := (0:ℝ)) (f := atTop (α := ℕ)))
  have hm' : ∀ᶠ n in atTop, Moment (F n) M := by
    filter_upwards [hb,hm] with n hn hi
    exact Moving.moment_of_weight hn.2.toDensity hn.1 hi.1 hi.2
  have hw : TestLimits atTop F := fun φ hφ hk => ⟨_,hx φ hφ hk⟩
  have ha : AgreesLocally atTop F F := fun _ => Eventually.of_forall fun _ _ _ => rfl
  obtain ⟨f,_,_,hf,_,_,_,hl⟩ := strong_limit hw hd hdens ha
    (hm'.mono fun n hn => ⟨hn,fun _ => le_rfl⟩)
  have he := Moving.identify hx (hm'.mono fun _ h => h.integrable) hf.toDensity hl
  have ha' := (hf.toDensity.canonical_ae he).symm.trans (hg.canonical_ae hg')
  exact hl.congr fun n => integral_congr_ae
    (ha'.mono fun _ heq => by dsimp; rw [heq])

#print axioms from_weak

end Glide
end
end Landau.Sharp
