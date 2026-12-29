module
public import Sharp.SplitHeat29CoolRun
public import Sharp.SplitHeat29CoolPay
public import Sharp.ChordHottest
public import Sharp.RampEarly
public import Sharp.SplitHeat29RectangleWeak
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

namespace Cool
open Turn Two Landau.Velocity.Walk BeamModel
open Landau.Sharp.Digits.Vector.CoreCool
section
open Rectangle
variable {t T δ a g : ℝ} {p : Tray}
variable {i k : Fin d}

theorem cloud_bound [NeZero d] {ι : Type*} [Fintype ι] {B : Cloud ι d}
    (hd : 4 ≤ d) (hv : MomentFlow ν) (he : ν 0 = B.start)
    (hk : ∀ i, Velocity.diagonal B.start i ≤ Velocity.diagonal B.start k) (ht : 0 < T)
    (hy : scale T ∈ Icc (1/3:ℝ) (1/2))
    (hw : diffusivity B.start k ≤ 1/4) :
    ScaledD ν T ≤ (d:ℝ)+19/20 := by
  let δ := diffusivity B.start k
  have hs : Standard B.start := he ▸ hv.normal 0 le_rfl
  have hm : MinDiffusion B.start δ := Chord.hottest_min hv.dim hs hk
  have hx := Orbit.clock_valid T
  have hδ : δ ∈ Icc (0:ℝ) (1/4) := ⟨hm.1,hw⟩
  have hl : Level k (weightsAt k T δ) := fun i j hi hj => by simp [weightsAt,Dual.axis,hi,hj]
  have hl' (t) (_ : t ∈ Ioc 0 T) (i) (hi : i ≠ k) :
      evolve (weightsAt k T δ) T t i = L d (high d T δ) (wc T) T t := by
    rw [weightsAt,BeamModel.weights,Dual.axis,ite_eq_right hi]
  have hP (t) (hu : t ∈ Ioc 0 T) (i) :
      evolve (weightsAt k T δ) T t i ≤ major d T δ t := by
    obtain ⟨p,g,a,v⟩ := feed hd hu hy hδ
    rw [weightsAt,BeamModel.weights,Dual.axis]
    split
    · exact v.majorizes.1
    exact v.majorizes.2
  have hz : (profile d T δ).toGauge.start (evolve (weightsAt k T δ) T 0) B.start k ≤
      account d T δ 0 := by simp [initial,profile,Delta.Gauge.start]
  have hu := Turn.Center.Cooling.physical hx hv.dim (rich hv.dim hs) hv he ht hk
    (positive_weight ht hm.1 k) hl (valid B.start k T δ) hm hl' hP hz (smooth d T δ).continuousOn
    (running hd hs (k:=k) rfl hm hy hδ)
  have hp' : (Orbit.clock.scheme B.start k (weightsAt k T δ) T).p T = weightsAt k T δ :=
    evolve_top _ _
  have hmatch (i) : 1/(Orbit.clock.scheme B.start k (weightsAt k T δ) T).p T i =
      2*(profile d T δ).shift k T i := by
    rw [hp']
    exact match_weight ht k i δ
  have hu' := hu.matched hv he rfl hmatch
  rw [hp'] at hu'
  obtain ⟨p,g,a,v⟩ := feed hd (t:=T) ⟨ht,le_rfl⟩ hy hδ
  rw [← Orbit.scaled]
  exact hu'.trans (v.balance hs (k:=k) rfl hm.1)

#print axioms cloud_bound
end

open Rectangle
variable {t T δ a g : ℝ} {p : Tray}
variable {i k : Fin d}

theorem full_flow (hd : 4 ≤ d) (hv : MomentFlow ν) (ht : 0 < t)
    (hy : scale t ∈ Icc (1/3:ℝ) (1/2))
    (hδ : ∀ k, (∀ i, Velocity.diagonal (ν 0) i ≤ Velocity.diagonal (ν 0) k) →
      diffusivity (ν 0) k ≤ 1/4) : ScaledD ν t ≤ (d:ℝ)+19/20 := by
  let : NeZero d := ⟨by omega⟩
  have hd' := hv.dim
  obtain ⟨k,_,hk⟩ := Finset.exists_max_image Finset.univ (Velocity.diagonal (ν 0))
    Finset.univ_nonempty
  have hh (i) := hk i (Finset.mem_univ i)
  have hw := hδ k hh
  · obtain ⟨E,_,_,_⟩ := universal_realization hd'
    by_contra! hx
    obtain ⟨ρ,hρ,hfew,hdiag,hu⟩ := atomic_violation E hd' hv ht (by positivity) hx
    have : IsProbabilityMeasure ρ := hρ.prob
    obtain ⟨_,_,B,hC⟩ := FewAtoms.cloud hfew hρ.prob
    have hmax (i) : Velocity.diagonal B.start i ≤ Velocity.diagonal B.start k := by
      rw [hC,hdiag,hdiag]
      exact hh i
    have hδ : diffusivity B.start k ≤ 1/4 := by
      rw [hC,diffusivity,hdiag]
      exact hw
    obtain ⟨hν,he⟩ := E.velocity_solution hρ hd'
    exact hu.not_ge (cloud_bound hd hν (he.trans hC.symm) hmax ht hy hδ)

#print axioms full_flow

end Cool

end SplitHeat
end Dual
end
end Landau.Sharp
