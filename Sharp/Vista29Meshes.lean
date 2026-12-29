module
public import Sharp.Vista29Sequence
public import Sharp.March29Delivers
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Vista
variable {d : ℕ}

open Dual.SplitHeat.Rectangle Dual.SplitHeat.BeamModel Landau.Dynamics Landau.Velocity.Walk
variable {t j a b δ : ℝ}
open Dual.SplitHeat
variable {w P B y v f : ℝ}
open Landau.Velocity.Atom Landau.Angular Landau.Paper Landau.Paper.TwoBeamAudit
variable {k : Fin d} {z : Space d} {ι : Type*} [Fintype ι] {C : Cloud ι d}

variable [NeZero d]


def Meshes (C : Cloud ι d) (k : Fin d) (t w B : ℝ) : Prop :=
  let δ := diffusivity C.start k
  ∀ ε, 0 < ε →
    March.FromMeshes C k t (price d δ t) (scale t) B
      1 (rateCap (beta d)) (5/4) (spent δ) (mass (beta d) (travelTime t) w) ε


/-- A sufficient condition using only local weak errors and
estimates on finite tracks. It does not require as input any
convergence of polynomial moments, densities, or scores. -/
theorem of_meshes (hd : 4 ≤ d)
    (h : ∀ m : ℕ, m ≤ d+d*(d+1)/2+1 → ∀ C : Cloud (Fin m) d, Standard C.start →
      ∀ k : Fin d, MinDiffusion C.start (diffusivity C.start k) →
        ∀ t w, Strip d t (diffusivity C.start k) w →
          Meshes C k t w (bill d t w)) :
    allTimes d = (d:ℝ≥0∞)+1 := by
  refine of_sequences hd fun m hm C hs k hk t w hu => ?_
  intro ε he
  exact (h m hm C hs k hk t w hu ε he).sequence (by omega) hs hu.time

#print axioms of_meshes

end Vista
end
end Landau.Sharp
