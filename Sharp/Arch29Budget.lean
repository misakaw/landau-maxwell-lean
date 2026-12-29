module
public import Sharp.Arch29Comparison
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Arch
variable {d : ℕ}

open Landau.Sharp.Dual Dual.SplitHeat Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open Landau.Velocity.Walk
open March (Grid)
open BeamModel (beta)
open Vista (clock damp cap normFactor chartUnit price Strip)
variable {T t r s u v ξ δ : ℝ} {i : ℕ} {g : Grid T}
open Flex (Mat)
open Sway (Track changeCov changeVec)
open scoped Matrix MatrixOrder
variable {x z L : Space d} {k : Fin d} {Q : Mat d}
open Branch Stage Roll
open Rim (Orth orbit later)
open Trace29 (pathHeatStep pathDriftStep rotatedFamily physicalStepVariance)
variable {m : Mesh d T} {w : m.Words}
open Vista (bill mass travelTime)
variable {ι : Type*} [Fintype ι] {J : Cloud ι d} {M : Space d} {ε η : ℝ}

/-- A single finite experiment must meet both estimates. The initial
parameter can be chosen strictly positive and can depend on the tolerance. -/
def Tests (J : Cloud ι d) (k : Fin d) (T v : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ (g : Grid T) (M : Space d) (s : ℝ),
    Flux.Tiny η g ∧ 0 ≤ M k ∧ s ∈ Ioc 0 (scale T) ∧
    signal J k g s ≤ bill d T v + η ∧
    ∀ ξ ∈ Icc s (scale T), rate J k g M ξ ≤ 5/4+η

theorem charge_continuous (d : ℕ) (δ T v : ℝ) :
    Continuous (charge d δ T v) := by
  unfold charge
  fun_prop

theorem charge_zero (d : ℕ) (δ T v : ℝ) :
    charge d δ T v 0 = Rim.allowance d δ T v := by
  rw [charge,add_zero,add_zero]
  rfl

theorem Tests.middle (h : Tests J k T v) (hs : Standard J.start)
    (hu : Strip d T (diffusivity J.start k) v) (ε : ℝ) (he : 0 < ε) :
    ∃ g : Grid T, Flux.Tiny ε g ∧
      Rim.middle J k g ≤ Rim.allowance d (diffusivity J.start k) T v + ε := by
  let δ := diffusivity J.start k
  have hv : ∀ᶠ η in 𝓝[>] (0:ℝ), charge d δ T v η < Rim.allowance d δ T v + ε :=
    by
      have ht : Tendsto (charge d δ T v) (𝓝[>] (0:ℝ)) (𝓝 (Rim.allowance d δ T v)) := by
        rw [← charge_zero]
        exact (charge_continuous d δ T v).continuousWithinAt
      exact ht.eventually (Iio_mem_nhds (lt_add_of_pos_right _ he))
  have hz : ∀ᶠ η in 𝓝[>] (0:ℝ), 0 < η ∧ η < ε ∧
      charge d δ T v η < Rim.allowance d δ T v + ε := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds he),
      hv] with η hη hlt hb
    exact ⟨hη,hlt,hb⟩
  obtain ⟨η,hp,hlt,hb⟩ := hz.exists
  obtain ⟨g,M,s,hg,hm,ht,ha,hr⟩ := h η hp
  exact ⟨g,fun i hi => ⟨(hg i hi).1,(hg i hi).2.trans hlt⟩,
    (comparison hs hu hg.increasing ht hm hp.le ha hr).trans hb.le⟩

#print axioms Tests.middle

end Arch
end
end Landau.Sharp
