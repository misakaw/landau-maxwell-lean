module
public import Sharp.FrameLaw29Assemble
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace FrameLaw
variable {d : ℕ}

open Landau.Sharp.Dual Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open March (Readout Grid)
open Flex (Mat)
open scoped Matrix BigOperators
variable {k : Fin d} {n m : ℕ} {p q : Space d → ℝ}
    {f g : Mat d → Space d → ℝ} {A : Mat d} {U V : Readout d}
    {T δ ξ v : ℝ} {G : ℕ → Grid T} {ν : Measure (Space d)}
open Branch (Word)
open Roll (Pair Sign)
open Observation (base hidden)
variable {x : Space d} {a : ℕ → ℝ} {S : ℕ → Readout d} {O : ℕ → Mat d}
open Reference (coefficient plain biased)
open Vane (sequence)
open Beryl (undo)
open Landau.Velocity.Walk
variable {Ω : Type*} [MeasurableSpace Ω] {π : Measure Ω} {Y : Ω → Space d} {Z : Ω → ℝ}
open Dual.SplitHeat.BeamModel (beta)
variable {μ : Measure (Frame k)} {w : Space d → ℝ}

/-- Sufficient conditions for a fixed input velocity. The signed test
can be realized on any coupling with the finer law. The prediction
estimate uses a separate, independent rotation with two known moments. -/
theorem limit [IsProbabilityMeasure ν]
    (hu : Vista.Strip d T δ v) (hy : MeasurePreserving Y π ν)
    (hν : Chime.Moments ν) (hl : Lyre.Light ν) (hq : Pearl.Score ν k q)
    (hz : MemLp Z 2 π) (hs : (∫ u, Z u*q (Y u) ∂π) ≤ 0)
    (h : ∀ G : ℕ → Grid T, Arch.Small T G → Tests k x δ G ν π Y Z)
    (hp : Prediction T k x ν q) : Beryl.Limit k x T δ := by
  intro G hg a ha ht
  obtain ⟨φ,hφ,μ,hμ,ho⟩ := subsequence G k
  have hg' := (Beryl.small_comp hg hφ.tendsto_atTop).2
  obtain ⟨w,hw,hb⟩ := hp μ hμ (ho.axes hu.dim hg')
  let _ := hμ
  refine ⟨φ,hφ.tendsto_atTop,?_⟩
  exact assemble hu hg' (a:=a ∘ φ) (fun n => ha (φ n)) (ht.comp hφ.tendsto_atTop)
    hy hν hl hq hz hs ((h G hg).comp hφ.tendsto_atTop) ho hw hb

#print axioms limit

end FrameLaw
end
end Landau.Sharp
