module
public import Sharp.Vista29Entrance
public import Sharp.Sway29Approx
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

def bill (d : ℕ) (t w : ℝ) := lead (beta d) (travelTime t) (scale t)*w

/-- Finite comparisons to be produced for the actual signed observable.
The comparison parameters carry a common error that can go to zero. -/
def Comparisons (C : Cloud ι d) (k : Fin d) (t w B : ℝ) : Prop :=
  let δ := diffusivity C.start k
  ∀ ε, 0 < ε →
    Sway.Approx C.p k (price d δ t) (scale t) (Hot.payment C k t) B
      1 (rateCap (beta d)) (5/4) (spent δ) (mass (beta d) (travelTime t) w) ε

theorem Strip.assemble (h : Strip d t (diffusivity C.start k) w)
    (hb : 0 ≤ B) (hB : B ≤ bill d t w) (hh : Comparisons C k t w B) :
    Hot.payment C k t ≤ Flame.envelope (scale t) w := by
  have hj := (small h.dim).1
  exact h.conclusion hB (Sway.of_approx (fun i => (C.positive i).le) h.fpos zero_lt_one
    (by unfold rateCap; positivity) hb hh)

theorem Strip.of_orientation {a : ι → ℝ}
    (h : Strip d t (diffusivity C.start k) w) (hs : Standard C.start)
    (he : ∀ i, Entrance (diffusivity C.start k) t k (C.z i) (a i))
    (hh : Comparisons C k t w (max 0 (∑ i, C.p i*a i))) :
    Hot.payment C k t ≤ Flame.envelope (scale t) w := by
  apply h.assemble (le_max_left _ _) (max_le _ (h.entrance hs he)) hh
  exact mul_nonneg (Real.sqrt_nonneg _) h.pos.le

/-- A sufficient approximation criterion. No comparison witness is
asserted by this theorem. The output is the original all-time constant. -/
theorem of_comparisons (hd : 4 ≤ d)
    (h : ∀ m : ℕ, m ≤ d+d*(d+1)/2+1 → ∀ C : Cloud (Fin m) d, Standard C.start →
      ∀ k : Fin d, MinDiffusion C.start (diffusivity C.start k) →
        ∀ t w, Strip d t (diffusivity C.start k) w →
          Comparisons C k t w (bill d t w)) :
    allTimes d = (d:ℝ≥0∞)+1 := by
  refine suffices_on_strip hd fun m hm C hs k hk t w hu => ?_
  exact hu.assemble (mul_nonneg (Real.sqrt_nonneg _) hu.pos.le) le_rfl
    (h m hm C hs k hk t w hu)

#print axioms Strip.assemble
#print axioms Strip.of_orientation
#print axioms of_comparisons

end Vista
end
end Landau.Sharp
