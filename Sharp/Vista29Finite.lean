module
public import Sharp.Vista29Meshes
public import Sharp.Flux29Uniform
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

/-- Existence of finite approximants for the two tracks. Each choice
of error and mesh tolerance requires only one finite experiment. -/
def FiniteTrials (C : Cloud ι d) (k : Fin d) (t w B : ℝ) : Prop :=
  let δ := diffusivity C.start k
  ∀ ε, 0 < ε → ∀ η, 0 < η →
    ∃ (g : March.Grid t) (A : Chime.Trial ι d), Flux.Tiny η g ∧
      A.Controlled C.p k (price d δ t) (scale t) B
        1 (rateCap (beta d)) (5/4) (spent δ) (mass (beta d) (travelTime t) w) ε ∧
      Flux.cost C k g ≤ ∑ i, C.p i * (A.packet (scale t) i).cost k

theorem FiniteTrials.comparisons (h : FiniteTrials C k t w B) (hd : 2 ≤ d)
    (hs : Standard C.start) (ht : 0 < t) : Comparisons C k t w B := by
  intro ε he
  obtain ⟨η,hη,hu⟩ := Flux.uniform hd hs ht k he
  obtain ⟨g,A,hg,ha,hc⟩ := h ε he η hη
  exact ha.approx (positive ht) ((show Hot.payment C k t - ε ≤ Flux.cost C k g by
    linarith only [(abs_lt.mp (hu g hg)).1]).trans hc)

/-- Sufficient finite-track criterion in the remaining short-time strip. -/
theorem of_trials (hd : 4 ≤ d)
    (h : ∀ m : ℕ, m ≤ d+d*(d+1)/2+1 → ∀ C : Cloud (Fin m) d, Standard C.start →
      ∀ k : Fin d, MinDiffusion C.start (diffusivity C.start k) →
        ∀ t w, Strip d t (diffusivity C.start k) w →
          FiniteTrials C k t w (bill d t w)) :
    allTimes d = (d:ℝ≥0∞)+1 := by
  refine of_comparisons hd fun m hm C hs k hk t w hu => ?_
  exact (h m hm C hs k hk t w hu).comparisons (by omega) hs hu.time

/-- A direct scalar alternative with no comparison paths among its inputs. -/
theorem of_costs (hd : 4 ≤ d)
    (h : ∀ m : ℕ, m ≤ d+d*(d+1)/2+1 → ∀ C : Cloud (Fin m) d, Standard C.start →
      ∀ k : Fin d, MinDiffusion C.start (diffusivity C.start k) →
        ∀ t w, Strip d t (diffusivity C.start k) w →
          ∀ ε, 0 < ε → ∃ g : March.Grid t, Flux.Tiny ε g ∧
            Flux.cost C k g ≤ Flame.envelope (scale t) w + ε) :
    allTimes d = (d:ℝ≥0∞)+1 := by
  refine suffices_on_strip hd fun m hm C hs k hk t w hu => ?_
  exact (Flux.bound_iff (by omega) hs hu.time k _).mpr (h m hm C hs k hk t w hu)

#print axioms of_trials
#print axioms of_costs

end Vista
end
end Landau.Sharp
