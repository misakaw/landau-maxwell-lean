module
public import Sharp.Pulse28Symbol
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Pulse

open Landau.Dynamics Landau.Velocity.Atom AngleLaw28

variable {p z x y u δ τ R : ℝ} {k X : Space 2}

variable {ρ : Measure (Space 2)} {ξ : Curve 2}

def transform (ρ : Measure (Space 2)) (k : Space 2) : ℂ :=
  ∫ X, pointFourier X k ∂ρ

def expected (δ t τ : ℝ) (k : Space 2) (ρ : Measure (Space 2)) :=
  ∫ X, symbol δ t τ k X ∂ρ

theorem split_integral {f : Space 2 → ℂ} (hf : Integrable f ρ)
    {g h : Space 2 → ℝ} (he : ∀ X, f X = g X + Complex.I*h X) :
    (∫ X, f X ∂ρ) = (pairing ρ g:ℂ)+Complex.I*(pairing ρ h:ℂ) := by
  have ha : ∀ X, (f X).re = g X := by intro X; rw [he]; simp
  have hb : ∀ X, (f X).im = h X := by intro X; rw [he]; simp
  apply Complex.ext
  · change RCLike.re (∫ X, f X ∂ρ) = _
    rw [← integral_re hf]
    change (∫ X, (f X).re ∂ρ) = _
    simp [ha,pairing]
  change RCLike.im (∫ X, f X ∂ρ) = _
  rw [← integral_im hf]
  change (∫ X, (f X).im ∂ρ) = _
  simp [hb,pairing]

theorem wave_integrable (ρ : Measure (Space 2)) [IsFiniteMeasure ρ] (k : Space 2) :
    Integrable (fun X => pointFourier X k) ρ := by
  have hc : Continuous (fun X => pointFourier X k) := by
    unfold pointFourier AngleLaw28.phase
    fun_prop
  refine (integrable_const 1).mono' hc.aestronglyMeasurable ?_
  exact ae_of_all _ fun X => (wave_norm _).le

theorem transform_split (ξ : Curve 2) (t : ℝ) [IsFiniteMeasure (ξ t)] (k : Space 2) :
    transform (ξ t) k = (cosineCharacteristic ξ k t:ℂ)+
      Complex.I*(sineCharacteristic ξ k t:ℂ) :=
  split_integral (wave_integrable _ k) (g:=cosineWave k) (h:=AngleLaw28.sineWave k)
    (fun X => wave_split (phase k X))

theorem symbol_integrable [IsFiniteMeasure ρ] (hρ : SecondMoments ρ)
    (hd : δ ∈ Icc (0:ℝ) 1) (ht : 0 ≤ t) (hτ : 0 ≤ τ) (k : Space 2) :
    Integrable (symbol δ t τ k) ρ := by
  have hc : Continuous (symbol δ t τ k) :=
    symbol_cont δ continuous_const continuous_const continuous_const continuous_id
  exact (((integrable_const (1:ℝ)).add hρ.total.integrable).const_mul
      (1+2*frequencyEnergy k)).mono' hc.aestronglyMeasurable
    (ae_of_all _ (symbol_bound hd ht hτ (k:=k) le_rfl))

theorem expected_zero (hd : δ ∈ Icc (0:ℝ) 1) (ht : 0 ≤ t) [IsFiniteMeasure (ξ t)]
    (hρ : SecondMoments (ξ t)) (k : Space 2) :
    expected δ t 0 k (ξ t) =
      (cosineGenerator (PlaneTilt.matrix 0 δ) ξ k t:ℂ)+
      Complex.I*(sineGenerator (PlaneTilt.matrix 0 δ) ξ k t:ℂ) := by
  rw [cosineGenerator_symbol,sineGenerator_symbol]
  exact split_integral (symbol_integrable hρ hd ht le_rfl k) (symbol_zero δ t k)

#print axioms expected_zero
#print axioms transform_split

end Pulse

end
end Landau.Sharp
