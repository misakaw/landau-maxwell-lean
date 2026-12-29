module
public import Sharp.FrameLaw29Tests
public import Sharp.FrameLaw29Parts
public import Sharp.Beryl29Joint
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

theorem assemble [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hu : Vista.Strip d T δ v) (hg : March.Fine G)
    (ha : ∀ n, a n ∈ Ioc 0 (scale T)) (ht : Tendsto a atTop (𝓝 0))
    (hy : MeasurePreserving Y π ν) (hν : Chime.Moments ν) (hl : Lyre.Light ν)
    (hq : Pearl.Score ν k q) (hz : MemLp Z 2 π) (hs : (∫ u, Z u*q (Y u) ∂π) ≤ 0)
    (h : Tests k x δ G ν π Y Z) (ho : Converges G μ)
    (hw : MemLp w 2 (law μ ν))
    (hb : (∫ u, (q u.2-w (rotated u))^2 ∂μ.prod ν) ≤ Beryl.variance T k x) :
    Nonempty (Pearl.Joint (sequence k x δ G a) (undo k x δ G a) k (Beryl.variance T k x)) :=
  ⟨{
    Ω := Frame k × Space d
    π := μ.prod ν
    μ := law μ ν
    ν := ν
    rotated := rotated
    original := Prod.snd
    p := q
    w := w
    prob := inferInstance
    prob' := inferInstance
    moment := moments hν
    moment' := hν
    tail := light hl
    tail' := hl
    left := left μ ν
    right := right μ ν
    mixed := mixed hν ho x (h.tracks hu hg ha ht hν)
    before := h.before hu hg ha ht hy hν hq.mem hz hs
    mem := hq.mem
    ibp := parts hν hq
    predict := hw
    loss := hb
  }⟩

structure Axes (T : ℝ) (μ : Measure (Frame k)) : Prop where
  first : ∀ y : Space d, y k = 0 → ∀ z : Space d,
    (∫ O, (matrix O *ᵥ y) ⬝ᵥ z ∂μ) = Vista.rho (beta d) T * (y ⬝ᵥ z)
  second : ∀ y : Space d, y k = 0 →
    (∫ O, ((matrix O *ᵥ y) ⬝ᵥ y)^2 ∂μ) =
      (beta d + (1-beta d)*(1-scale T))*(y ⬝ᵥ y)^2

theorem Converges.axes (ho : Converges G μ) (hd : 4 ≤ d) (hg : March.Fine G) :
    Axes T μ :=
  ⟨fun _ hy z => ho.first hd hg hy z,fun _ hy => ho.axial (by omega) hg hy⟩

def Prediction (T : ℝ) (k : Fin d) (x : Space d)
    (ν : Measure (Space d)) (q : Space d → ℝ) : Prop :=
  ∀ μ : Measure (Frame k), IsProbabilityMeasure μ → Axes T μ →
    ∃ w, MemLp w 2 (law μ ν) ∧
      (∫ u, (q u.2-w (rotated u))^2 ∂μ.prod ν) ≤ Beryl.variance T k x

#print axioms assemble
#print axioms Converges.axes

end FrameLaw
end
end Landau.Sharp
