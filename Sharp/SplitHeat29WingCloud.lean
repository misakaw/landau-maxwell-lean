module
public import Sharp.SplitHeat29WingPay
public import Sharp.Turn29CenterPhysical
public import Sharp.ChordHottest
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

namespace Wing
open Turn Two Landau.Velocity.Walk BeamModel
open Landau.Sharp.Digits.Vector.CoreWing
open Rectangle
variable {t T δ a g : ℝ} {p : Tray}
variable {i k : Fin d}

theorem cloud_bound [NeZero d] {ι : Type*} [Fintype ι] {B : Cloud ι d}
    (hd : 4 ≤ d) (hv : MomentFlow ν) (he : ν 0 = B.start)
    (hk : ∀ i, Velocity.diagonal B.start i ≤ Velocity.diagonal B.start k) (ht : 0 < T)
    (hy : scale T ≤ 1/10)
    (hw : diffusivity B.start k ≤ (1+beta d)*scale T)
    (hbnd : 1 ≤ 8*(diffusivity B.start k/((1+beta d)*scale T))+10*scale T) :
    ScaledD ν T ≤ (d:ℝ)+1 := by
  let δ := diffusivity B.start k
  have hs : Standard B.start := he ▸ hv.normal 0 le_rfl
  have hm : MinDiffusion B.start δ := Chord.hottest_min hv.dim hs hk
  have hx := Orbit.clock_valid T
  have hδ : δ ∈ Icc 0 ((1+beta d)*scale T) := ⟨hm.1,hw⟩
  have hl : Level k (weightsAt k T δ) := fun i j hi hj => by simp [weightsAt,Dual.axis,hi,hj]
  have hl' (t) (_ : t ∈ Ioc 0 T) (i) (hi : i ≠ k) :
      evolve (weightsAt k T δ) T t i = L d (high d T δ) (wc T) T t := by
    rw [weightsAt,BeamModel.weights,Dual.axis,ite_eq_right hi]
  have hP (t) (hu : t ∈ Ioc 0 T) (i) :
      evolve (weightsAt k T δ) T t i ≤ major d T δ t := by
    obtain ⟨p,g,a,v⟩ := feed hd hu hy hδ hbnd
    rw [weightsAt,BeamModel.weights,Dual.axis]
    split
    · exact v.majorizes.1
    exact v.majorizes.2
  have hz : (profile d T δ).toGauge.start (evolve (weightsAt k T δ) T 0) B.start k ≤
      account d T δ 0 := by simp [initial,profile,Delta.Gauge.start]
  have hu := Turn.Center.physical hx hv.dim (rich hv.dim hs) hv he ht hk
    (positive_weight ht hm.1 k) hl (valid B.start k T δ) hm hl' hP hz (smooth d T δ).continuousOn
    (running hd hs (k:=k) rfl hm hy hδ hbnd)
  have hp' : (Orbit.clock.scheme B.start k (weightsAt k T δ) T).p T = weightsAt k T δ :=
    evolve_top _ _
  have hmatch (i) : 1/(Orbit.clock.scheme B.start k (weightsAt k T δ) T).p T i =
      2*(profile d T δ).shift k T i := by
    rw [hp']
    exact match_weight ht k i δ
  have hu' := hu.matched hv he rfl hmatch
  rw [hp'] at hu'
  obtain ⟨p,g,a,v⟩ := feed hd (t:=T) ⟨ht,le_rfl⟩ hy hδ hbnd
  rw [← Orbit.scaled]
  exact hu'.trans (v.balance hs (k:=k) rfl hm.1)

#print axioms cloud_bound

end Wing

end SplitHeat
end Dual
end
end Landau.Sharp
