module
public import Sharp.Vista29Assembly
public import Sharp.Chime29Limit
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


def Sequences (C : Cloud ι d) (k : Fin d) (t w B : ℝ) : Prop :=
  let δ := diffusivity C.start k
  ∀ ε, 0 < ε →
    Nonempty (Chime.Sequence C k t (price d δ t) (scale t) B
      1 (rateCap (beta d)) (5/4) (spent δ) (mass (beta d) (travelTime t) w) ε)

theorem Sequences.comparisons (h : Sequences C k t w B) (hd : 2 ≤ d)
    (hs : Standard C.start) (ht : 0 < t) : Comparisons C k t w B := by
  intro ε he
  obtain ⟨A⟩ := h ε he
  exact A.approx hd hs ht (positive ht) he

/-- A sufficient condition in which all endpoint convergence statements
are for polynomial test functions. Existence of these controlled paths
on the remaining strip is a separate problem. -/
theorem of_sequences (hd : 4 ≤ d)
    (h : ∀ m : ℕ, m ≤ d+d*(d+1)/2+1 → ∀ C : Cloud (Fin m) d, Standard C.start →
      ∀ k : Fin d, MinDiffusion C.start (diffusivity C.start k) →
        ∀ t w, Strip d t (diffusivity C.start k) w →
          Sequences C k t w (bill d t w)) :
    allTimes d = (d:ℝ≥0∞)+1 := by
  refine of_comparisons hd fun m hm C hs k hk t w hu => ?_
  exact (h m hm C hs k hk t w hu).comparisons (by omega) hs hu.time

#print axioms of_sequences

end Vista
end
end Landau.Sharp
