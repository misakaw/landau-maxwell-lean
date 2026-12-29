module
public import Sharp.SplitHeat29FlameExact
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

theorem small_width (hd : 2 ≤ d) (hs : Arc.thinSpot d b t (order d*δ)) :
    δ ≤ (1+beta d)*scale t/8 := by
  have hq := order_pos hd
  have he : order d*(1+beta d) = (d:ℝ) := by
    unfold beta
    field_simp
    unfold order
    ring
  have hx := hs.2.2.2
  apply (mul_le_mul_iff_right₀ hq).mp
  rw [← mul_div_assoc,← mul_assoc,he]
  linarith only [hx,mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) (sq_nonneg (scale t))]

/-- The payment is computed from the prescribed signed equation.
No upper bound on it appears as an assumption on the original data. -/
def test [NeZero d] (E : Experiment d) (b : ℝ) : Prop :=
  ∀ m : ℕ, m ≤ d+d*(d+1)/2+1 → ∀ B : Cloud (Fin m) d, Standard B.start →
    ∀ i : Fin d, MinDiffusion B.start (diffusivity B.start i) →
      ∀ t, Arc.thinSpot d b t (order d*diffusivity B.start i) →
        10*scale t+scale t^2 < 1 →
        (d:ℝ)*scale t^3 < 8*(order d*diffusivity B.start i) →
        allowance d t (diffusivity B.start i) < Hot.payment B i t →
        ScaledD (E.pathLaw B.start) t ≤ (d:ℝ)+1

theorem original_iff [NeZero d] (hd : 4 ≤ d) :
    ∃ b > (0:ℝ), ∀ E : Experiment d,
      allTimes d = (d:ℝ≥0∞)+1 ↔ test E b := by
  obtain ⟨b,hb,h⟩ := Arc.original_iff hd
  refine ⟨b,hb,?_⟩
  intro E
  rw [h E]
  constructor
  · exact fun ht m hm B hB i hi t hs _ _ _ => ht m hm B hB i hi t hs
  intro ht m hm B hB i hi t hs
  have hd' : 2 ≤ d := by omega
  obtain ⟨hv,he⟩ := E.velocity_solution hB hd'
  have hy : scale t ≤ 1/10 :=
    hs.2.1.2.le.trans (sub_le_self _ (by positivity))
  have hq := order_pos hd'
  have hh (j) : Velocity.diagonal B.start j ≤ Velocity.diagonal B.start i := by
    have h' := (div_le_div_iff_of_pos_right hq).mp (hi.2.2 j)
    linarith only [h']
  rcases lt_or_ge (10*scale t+scale t^2) 1 with hu|hu
  · rcases lt_or_ge ((d:ℝ)*scale t^3) (8*(order d*diffusivity B.start i)) with hw|hw
    · rcases lt_or_ge (allowance d t (diffusivity B.start i)) (Hot.payment B i t) with hp|hp
      · exact ht m hm B hB i hi t hs hu hw hp
      exact (excess hd hv he hh hs.1 hy (small_width hd' hs)).trans
        (add_le_of_nonpos_right (sub_nonpos.mpr hp))
    exact cloud_bound hd hv he hh hs.1 hy hw
  exact weak_bound hd hv.toWeak (hv.normal 0 le_rfl).normalized hs.1 hu

#print axioms small_width
#print axioms original_iff

end Flame

end SplitHeat
end Dual
end
end Landau.Sharp
