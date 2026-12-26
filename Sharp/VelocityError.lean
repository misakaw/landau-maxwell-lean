module
public import Sharp.LawTangent
public import Sharp.VelocityPair
public import Sharp.ScoreSpread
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

variable {U : Channel d → Ω → ℝ} {V : Ω → Space d}

variable {μ : Measure (Space d)}

theorem observed_velocity_error (hμ : Standard μ) (hy : MeasurePreserving Y P μ)
    (hu : WeakScores P Y U) (hV : ∀ i, MemLp (fun ω => V ω i) 2 P) (n : ℕ) (i : Fin d) :
    |(∫ ω, U (.inl i) ω * V ω i ∂P) +
      (∫ z, D i (logMix μ (regR n) (regS n)) (observe Y (regR n) z) *
          liftedVelocity V (regR n) z i ∂P.prod (normalNoise d (regS n)))| ≤
    Real.sqrt (spread P μ U n (.inl i)) * Real.sqrt (∫ ω, (V ω i)^2 ∂P) := by
  have := hμ.prob
  let r := regR n
  let s := regS n
  let u := logMix μ r s
  let Q := P.prod (normalNoise d s)
  let c : Channel d := .inl i
  have hs : 0 < s := (rescaling_reg n).2.1
  have := normalNoise_prob d hs
  have ho := observe_law hy r hs
  have hf : MeasurePreserving Prod.fst Q P := measurePreserving_fst
  have hN : IsProbabilityMeasure (densityMeasure (gauss (d := d) (regS n))) := normalNoise_prob d hs
  have hc := observation_cross hμ hy hu n i ho
  have hp := (hμ.prepared_mix r hs).score i
  have hU : Mean P (∫ ω, U c ω ^ 2 ∂P) (fun ω => U c ω ^ 2) :=
    ⟨(hu c).1.integrable_sq,rfl⟩
  have h := velocity_pair_error (P := Q) (r := r) (U := fun z : Ω × Space d => U c z.1)
    (S := fun z => D i u (observe Y r z)) (V := fun z => V z.1 i)
    ((hu c).1.comp_measurePreserving hf) (hp.comp_measurePreserving ho)
    ((hV i).comp_measurePreserving hf) (hU.preserving (T := Prod.fst) hf) ((mean_energy hp).preserving ho) hc
  have he : (∫ z, U c z.1 * V z.1 i ∂Q) = ∫ ω, U c ω * V ω i ∂P := by
    simpa only [probReal_univ,one_smul] using integral_fun_fst (μ := P) (ν := normalNoise d s)
      (fun ω => U c ω * V ω i)
  have he' : (∫ z, (V z.1 i)^2 ∂Q) = ∫ ω, (V ω i)^2 ∂P := by
    simpa only [probReal_univ,one_smul] using integral_fun_fst (μ := P) (ν := normalNoise d s)
      (fun ω => (V ω i)^2)
  rw [he,he'] at h
  exact h

end
end Landau.Sharp
