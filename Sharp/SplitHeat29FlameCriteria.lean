module
public import Sharp.SplitHeat29FlameReduction
public import Sharp.SplitHeat29FlameEnvelope
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)}

namespace Dual
open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

namespace SplitHeat

namespace Flame
open Turn Two Landau.Velocity.Walk BeamModel
open Landau.Sharp.Digits.Vector.CoreFlame
open Band (mix Flat mix_sq mix_le wall wall_input elapsed ratio high major
  profile weightsAt scheme valid positive_weight match_weight vertex cold_info
  principal H0 H0_deriv width portion portion_eq tangent_sq)
open Rectangle Landau.Paper Landau.Paper.TwoBeamAudit
variable {t b δ : ℝ}

theorem width_interval (hd : 4 ≤ d) (hs : Arc.thinSpot d b t (order d*δ))
    (hw : (d:ℝ)*scale t^3 < 8*(order d*δ)) :
    scale t^2 < 8*Band.width d t δ ∧ 8*Band.width d t δ < 1-10*scale t := by
  have hq := order_pos (d:=d) (by omega)
  have he : order d*(1+beta d) = (d:ℝ) := by
    unfold beta
    field_simp
    unfold order
    ring
  have hj := (Rectangle.small hd).1
  have ht := positive hs.1
  have hr : 0 < (1+beta d)*scale t := by positivity
  have hu := hs.2.2.2
  rw [Band.width,← mul_div_assoc,lt_div_iff₀ hr,div_lt_iff₀ hr]
  rw [← he] at hw hu
  constructor
  · apply (mul_lt_mul_iff_right₀ hq).mp
    linarith only [hw]
  apply (mul_lt_mul_iff_right₀ hq).mp
  linarith only [hu]

/-- A sufficient test for the upper bound, using only the signed
quantity of the actual cloud on a strict open parameter region. -/
theorem criterion [NeZero d] (hd : 4 ≤ d)
    (h : ∀ m : ℕ, m ≤ d+d*(d+1)/2+1 → ∀ B : Cloud (Fin m) d, Standard B.start →
      ∀ i : Fin d, MinDiffusion B.start (diffusivity B.start i) →
        ∀ t, 0 < t → ∀ w, w = Band.width d t (diffusivity B.start i) →
          scale t^2 < 8*w → 8*w < 1-10*scale t →
            Hot.payment B i t ≤ envelope (scale t) w) :
    allTimes d = (d:ℝ≥0∞)+1 := by
  obtain ⟨b,_,hr⟩ := original_iff hd
  let E : Experiment d := Classical.choice (nonempty_experiment (d := d))
  apply (hr E).mpr
  intro m hm B hB i hi t hs _ hw hp
  obtain ⟨h₁,h₂⟩ := width_interval hd hs hw
  have hx := h m hm B hB i hi t hs.1 _ rfl h₁ h₂
  exfalso
  apply hp.not_ge
  exact hx.trans (envelope_bound (positive hs.1).le
    (by linarith only [h₁,sq_nonneg (scale t)]) (by linarith only [h₂]))

#print axioms width_interval
#print axioms criterion

end Flame

end SplitHeat
end Dual
end
end Landau.Sharp
