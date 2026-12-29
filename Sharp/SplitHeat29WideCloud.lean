module
public import Sharp.SplitHeat29WideReserve
public import Sharp.SplitHeat29FlameCriteria
public import Sharp.Vista29Strip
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
variable {t T δ : ℝ} {k : Fin d}

theorem wide_excess [NeZero d] {ι : Type*} [Fintype ι] {B : Cloud ι d}
    (hd : 4 ≤ d) (hv : MomentFlow ν) (he : ν 0 = B.start)
    (hk : ∀ i, Velocity.diagonal B.start i ≤ Velocity.diagonal B.start k) (ht : 0 < T)
    (hy : scale T ≤ 1/10)
    (hw : diffusivity B.start k ≤ (1+beta d)*scale T/8) :
    ScaledD ν T ≤ (d:ℝ)+1 +
      (Hot.payment B k T-wide (scale T) (Band.width d T (diffusivity B.start k))) := by
  let δ := diffusivity B.start k
  have hs : Standard B.start := he ▸ hv.normal 0 le_rfl
  have hm : MinDiffusion B.start δ := Chord.hottest_min hv.dim hs hk
  have : Nonempty ι := by
    by_contra h
    let := not_nonempty_iff.mp h
    have h' := B.total
    simp at h'
  have hδ : δ ∈ Icc 0 ((1+beta d)*scale T/8) := ⟨hm.1,hw⟩
  have hl : Level k (Band.weightsAt k T δ) := fun i j hi hj => by simp [Band.weightsAt,Dual.axis,hi,hj]
  have hl' (t) (_ : t ∈ Ioc 0 T) (i) (hi : i ≠ k) :
      evolve (Band.weightsAt k T δ) T t i = L d (Band.high T δ) (wc T) T t := by
    rw [Band.weightsAt,BeamModel.weights,Dual.axis,ite_eq_right hi]
  have hP (t) (hu : t ∈ Ioc 0 T) (i) :
      evolve (Band.weightsAt k T δ) T t i ≤ Band.major d T δ t := by
    obtain ⟨p,g,a,v⟩ := feed hd hu hy hδ
    rw [Band.weightsAt,BeamModel.weights,Dual.axis]
    split
    · exact v.majorizes.1
    exact v.majorizes.2
  have hz : (Band.profile T δ).toGauge.start (evolve (Band.weightsAt k T δ) T 0) B.start k ≤
      account d T δ 0 := by simp [initial,Band.profile,Delta.Gauge.start]
  have hu := Hot.matched hv.dim hv he ht hk (Band.positive_weight ht hm.1 k) hl
    (Band.valid B.start k T δ) rfl hm hl' hP hz (smooth d T δ).continuousOn
    (running hd hs (k:=k) rfl hm hy hδ) (fun i => Band.match_weight ht k i δ)
  obtain ⟨p,g,a,v⟩ := feed hd (t:=T) ⟨ht,le_rfl⟩ hy hδ
  have hlm : wide (scale T) (Band.width d T δ) = wide p.y p.w := by rw [v.index,v.last]
  change ScaledD ν T ≤ (d:ℝ)+1 + (Hot.payment B k T-wide (scale T) (Band.width d T δ))
  rw [hlm]
  exact hu.trans (v.wide_balance hs (k:=k) rfl hm.1 (Hot.payment B k T))

/-- A second sufficient bound on the same signed cost. The cloud,
the time range and the criterion for the original optimal constant
are unchanged. -/
theorem wide_criterion [NeZero d] (hd : 4 ≤ d)
    (h : ∀ m : ℕ, m ≤ d+d*(d+1)/2+1 → ∀ B : Cloud (Fin m) d, Standard B.start →
      ∀ i : Fin d, MinDiffusion B.start (diffusivity B.start i) →
        ∀ t w, Vista.Strip d t (diffusivity B.start i) w →
          Hot.payment B i t ≤ wide (scale t) w) :
    allTimes d = (d:ℝ≥0∞)+1 := by
  obtain ⟨b,_,hr⟩ := original_iff hd
  let E : Experiment d := Classical.choice (nonempty_experiment (d := d))
  apply (hr E).mpr
  intro m hm B hB i hi t hs _ hw _
  obtain ⟨h₁,h₂⟩ := width_interval hd hs hw
  have hp := h m hm B hB i hi t _ ⟨hd,hs.1,rfl,h₁,h₂⟩
  have hd' : 2 ≤ d := by omega
  obtain ⟨hv,he⟩ := E.velocity_solution hB hd'
  have hy : scale t ≤ 1/10 :=
    hs.2.1.2.le.trans (sub_le_self _ (by positivity))
  have hq := order_pos hd'
  have hh (j) : Velocity.diagonal B.start j ≤ Velocity.diagonal B.start i := by
    have h' := (div_le_div_iff_of_pos_right hq).mp (hi.2.2 j)
    linarith only [h']
  exact (wide_excess hd hv he hh hs.1 hy (small_width hd' hs)).trans
    (add_le_of_nonpos_right (sub_nonpos.mpr hp))

#print axioms wide_excess
#print axioms wide_criterion

end Flame

end SplitHeat
end Dual
end
end Landau.Sharp
