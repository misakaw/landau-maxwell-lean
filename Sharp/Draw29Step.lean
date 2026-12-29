module
public import Sharp.Draw29Entry
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Draw
variable {d : ℕ}

open Landau.Sharp.Dual Dual.SplitHeat Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open Landau.Velocity.Walk
open March (Grid)
open Flex (Mat)
open BeamModel (beta)
open Loom (Row Table Slots atWord applyTo)
open Recursion (Linear basis)
open scoped Matrix BigOperators
variable {k i j : Fin d} {n N : ℕ} {r l b h θ : ℝ}
    {x u z : Space d}
open Increment (State Slot pack view update field drivers number expand)
open Quadrature (law Node weight)
open ProbabilityTheory
open scoped NNReal
variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ mΩ} {B : Axis d → ℝ → Ω → ℝ} {s t : ℝ} {Y : Ω → State d}
open Increment (Test linear_state linear_noise actual)
open Loom (power)
variable {A C : Slots (Slot d) n} {g : Grid 1}

def advance (k : Fin d) (b l : ℝ) (z : Space d) (s t : ℝ)
    (B : Axis d → ℝ → Ω → ℝ) (Y : Ω → State d) (w : Ω) :=
  update k b l z s 1 (drivers k (raw B s t w)) (Y w)

theorem KnownMoments.linear (hm : KnownMoments P Y) (n : ℕ) :
    Loom.Respects n (fun f => ∫ w, f (Y w) ∂P) := by
  intro c
  change (∫ w, ∑ A, c A * atWord n (Y w) A ∂P) = _
  rw [integral_finsetSum _ (fun A _ => (hm n A).const_mul (c A))]
  exact Finset.sum_congr rfl fun A _ => integral_const_mul _ _

theorem advance_moments (hB : StandardDrivers P F B) (hs : 0 ≤ s) (hst : s ≤ t)
    (hy : Measurable[F s] Y) (hm : KnownMoments P Y)
    (k : Fin d) (b l : ℝ) (z : Space d) :
    KnownMoments P (advance k b l z s t B Y) := by
  intro n A
  simp only [advance,expand_word]
  exact integrable_finsetSum _ (fun C _ => (product hB hs hst hy hm k b l z A C).1)

def averaged (k : Fin d) (b l : ℝ) (z : Space d) (s θ : ℝ)
    (A C : Slots (Slot d) n) :=
  ∑ u : Node (D d) n, Quadrature.weight (D d) n u * power n (mat k b l z s θ u.val) A C

theorem sum_update (k : Fin d) (b l : ℝ) (z : Space d) (s θ : ℝ)
    (A : Slots (Slot d) n) (X : State d) :
    (∑ u : Node (D d) n, Quadrature.weight (D d) n u *
      atWord n (update k b l z s θ (actual k n u) X) A) =
      Loom.test (averaged k b l z s θ A) X := by
  simp only [actual,expand_word,Loom.test,averaged,Finset.mul_sum,Finset.sum_mul,mul_assoc]
  exact Finset.sum_comm

theorem advance_integral (hB : StandardDrivers P F B) (hs : 0 ≤ s) (hst : s ≤ t)
    (hy : Measurable[F s] Y) (hm : KnownMoments P Y)
    (k : Fin d) (b l : ℝ) (z : Space d) (A : Slots (Slot d) n) :
    (∫ w, atWord n (advance k b l z s t B Y w) A ∂P) =
      ∫ w, ∑ u : Node (D d) n, Quadrature.weight (D d) n u *
        atWord n (update k b l z s (Real.sqrt (t-s)) (actual k n u) (Y w)) A ∂P := by
  simp only [sum_update,advance,expand_word]
  rw [integral_finsetSum _ (fun C _ => (product hB hs hst hy hm k b l z A C).1)]
  refine Eq.trans ?_ (hm.linear n (averaged k b l z s (Real.sqrt (t-s)) A)).symm
  exact Finset.sum_congr rfl fun C _ => (product hB hs hst hy hm k b l z A C).2

#print axioms advance_moments
#print axioms advance_integral

end Draw
end
end Landau.Sharp
