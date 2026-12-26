module
public import Sharp.ObservationMean
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open Landau.Dynamics
open scoped ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

variable {d : ℕ} {ν : Curve d} {r s a b t : ℝ}
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Y Z : Ω → Space d}

variable {μ : Measure (Space d)} {U : Channel d → Ω → ℝ}

/-- The sign is fixed by the score convention of WeakScores. -/
theorem observation_cross (hμ : Standard μ) (hy : MeasurePreserving Y P μ)
    (hu : WeakScores P Y U) (n : ℕ) (i : Fin d)
    [IsProbabilityMeasure (densityMeasure (gauss (d := d) (regS n)))]
    (ho : MeasurePreserving (fun z : Ω × Space d => z.2 + regR n • Y z.1)
      (P.prod (densityMeasure (gauss (regS n)))) (law (logMix μ (regR n) (regS n)))) :
    Mean (P.prod (densityMeasure (gauss (regS n))))
      (-(regR n)*info (logMix μ (regR n) (regS n)) i)
      (fun z => U (.inl i) z.1 *
        D i (logMix μ (regR n) (regS n)) (z.2 + regR n • Y z.1)) := by
  have := hμ.prob
  let r := regR n
  let s := regS n
  let u := logMix μ r s
  let c : Channel d := .inl i
  let Q := P.prod (densityMeasure (gauss (d := d) s))
  let f (z : Ω × Space d) := U c z.1 * D i u (z.2+r • Y z.1)
  have hs : 0 < s := (rescaling_reg n).2.1
  have hp := (hμ.prepared_mix r hs).score i
  have hfst : MeasurePreserving Prod.fst Q P := measurePreserving_fst
  have hm : Mean Q (∫ z, f z ∂Q) f :=
    ⟨((hu c).1.comp_measurePreserving hfst).integrable_mul
      (hp.comp_measurePreserving ho),rfl⟩
  refine hm.change_value ?_
  have h₁ := weighted_observation (F := U c) (G := D i u) hy.measurable r hs hm
  have h₂ := ((mean_energy hp).to_volume (smooth_logMix μ r hs).continuous).scale (-r)
  apply h₁.eq h₂
  intro x
  have htest := (hu c).2 n x
  have ha := ((channel_kernel μ c x r hs).preserving hy).value
  have hh : (∫ ω, kernel r s x (Y ω) * U c ω ∂P) =
      -r * (mix μ r s x * D i u x) := htest.trans ha
  rw [hh,exp_logMix μ r hs]
  change -r * (mix μ r s x * D i u x) * D i u x = -r * (mix μ r s x * (D i u x)^2)
  ring

end
end Landau.Sharp
