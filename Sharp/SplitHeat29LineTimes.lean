module
public import Sharp.SplitHeat29LinePrimitive
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Dual
open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

namespace SplitHeat

namespace BeamModel
open Turn Two Landau.Velocity.Walk
variable {i j k : Fin d} {T : ℝ} {G : Profile} {p : Space d}

variable {τ σ : ℕ → ℝ} {z : ℝ}

/-- Sampling times may approach either end of the rescaled interval. -/
structure Pair (τ σ : ℕ → ℝ) (z : ℝ) : Prop where
  time : Tendsto τ atTop (𝓝[>] (0:ℝ))
  sample : ∀ m, σ m ∈ Ioc 0 (τ m)
  ratio : Tendsto (fun m => σ m/τ m) atTop (𝓝 z)

theorem Pair.pos (h : Pair τ σ z) (m : ℕ) : 0 < τ m :=
  lt_of_lt_of_le (h.sample m).1 (h.sample m).2

theorem Pair.spos (h : Pair τ σ z) (m : ℕ) : 0 < σ m := (h.sample m).1

theorem Pair.le (h : Pair τ σ z) : z ≤ 1 :=
  le_of_tendsto h.ratio (Eventually.of_forall fun m =>
    (div_le_one (h.pos m)).mpr (h.sample m).2)

theorem Pair.T0 (h : Pair τ σ z) : Tendsto τ atTop (𝓝 0) :=
  h.time.mono_right nhdsWithin_le_nhds

theorem Pair.s0 (h : Pair τ σ z) : Tendsto σ atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h.T0
    (fun m => (h.spos m).le) (fun m => (h.sample m).2)

theorem Pair.small (h : Pair τ σ z) : Tendsto σ atTop (𝓝[>] (0:ℝ)) :=
  tendsto_nhdsWithin_iff.mpr ⟨h.s0,Eventually.of_forall h.spos⟩

theorem Pair.remaining (h : Pair τ σ z) :
    Tendsto (fun m => τ m-σ m) atTop (𝓝[≥] (0:ℝ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall fun m =>
    sub_nonneg.mpr (h.sample m).2⟩
  simpa only [sub_zero] using h.T0.sub h.s0

#print axioms Pair.small
#print axioms Pair.remaining

end BeamModel

end SplitHeat
end Dual
end
end Landau.Sharp
