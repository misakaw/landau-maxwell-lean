module
public import Sharp.VelocityError
public import Sharp.SpreadLimit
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

def tangentPair (P : Measure Ω) (U : Channel d → Ω → ℝ) (V : Ω → Space d) : ℝ :=
  ∑ i, ∫ ω, U (.inl i) ω * V ω i ∂P

/-- The exact closed Landau production is recovered for every
optimal system of weak scores on the original probability space. -/
theorem tangent_identity (hv : MomentFlow ν) (ht : 0 < t)
    (hm : LawTangent P ν t Y V) (hu : WeakScores P Y U)
    (hc : scoreCost P (prescribed (ν 0) t) 1 U = dissipationAt ν t + d) :
    dissipationAt ν t = tangentPair P U V := by
  let A (n : ℕ) (i : Fin d) :=
    ∫ z, D i (logMix (ν t) (regR n) (regS n)) (observe Y (regR n) z) *
      liftedVelocity V (regR n) z i ∂P.prod (normalNoise d (regS n))
  let B (i : Fin d) := ∫ ω, U (.inl i) ω * V ω i ∂P
  have hi (i) : Tendsto (fun n => -A n i) atTop (𝓝 (B i)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have hl := (spread_vanishes hv ht hm.1 hu hc i).sqrt.mul_const (Real.sqrt (∫ ω, (V ω i)^2 ∂P))
    rw [Real.sqrt_zero,zero_mul] at hl
    apply squeeze_zero (fun n => norm_nonneg _) _ hl
    intro n
    rw [Real.norm_eq_abs,show -A n i-B i = -(B i + A n i) by ring, abs_neg]
    exact observed_velocity_error (hv.normal t ht.le) hm.1 hu hm.2.1 n i
  have hh : Tendsto (fun n => ∑ i, -A n i) atTop (𝓝 (tangentPair P U V)) :=
    tendsto_finsetSum Finset.univ fun i _ => hi i
  obtain ⟨hf,he,_,hfin⟩ := hv.regular (static_estimate hv.dim) ht
  have hs : Standard (densityMeasure (canonicalDensity (ν t))) := he ▸ hv.normal t ht.le
  have hl : Tendsto (fun n => along (flowCoeff ν (regR n) (regS n))
      (flowLog ν (regR n) (regS n)) t) atTop (𝓝 (dissipationAt ν t)) := by
    refine (hf.regProd_limit hs hv.dim hfin).congr fun n => ?_
    change regProd (canonicalDensity (ν t)) n = smoothedProduction (ν t) (regR n) (regS n)
    rw [regProd,← he]
  apply tendsto_nhds_unique hl
  refine hh.congr fun n => ?_
  rw [Finset.sum_neg_distrib, tangent_regularization hv (rescaling_reg n) ht hm]
  rfl

theorem tangent_realization (hv : MomentFlow ν) (ht : 0 < t)
    (hm : LawTangent P ν t Y V) :
    ∃ U : Channel d → Ω → ℝ, WeakScores P Y U ∧
      scoreCost P (prescribed (ν 0) t) 1 U = dissipationAt ν t + d ∧
      dissipationAt ν t = tangentPair P U V := by
  obtain ⟨U,hu,hc⟩ := (score_minimum hv.dim hv ht hm.1).1
  exact ⟨U,hu,hc,tangent_identity hv ht hm hu hc⟩

end
end Landau.Sharp
