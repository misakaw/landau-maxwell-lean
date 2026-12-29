module
public import Sharp.Recursion29Symmetry
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Increment
variable {d : ℕ}

open Landau.Sharp.Dual Dual.SplitHeat Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open Landau.Velocity.Walk
open March (Grid)
open Flex (Mat)
open BeamModel (beta)
open Loom (Row Table Slots atWord applyTo)
open Recursion (Linear basis)
open scoped Matrix BigOperators
variable {k i j : Fin d} {n m : ℕ} {r l b h θ : ℝ}
    {x u z : Space d} {Ω Λ : Type} [Fintype Ω] [Fintype Λ]

abbrev Channel (d : ℕ) := Fin d ⊕ Fin d
abbrev Noise (d : ℕ) := Row (Channel d)

def pair (u h : Space d) : Noise d := Sum.elim u h
def turn (g : Noise d) : Space d := fun i => g (.inl i)
def heat (g : Noise d) : Space d := fun i => g (.inr i)

def gram (k : Fin d) : Channel d → Channel d → ℝ
  | .inl i, .inl j => if i=j then Hinge.split k 0 (beta d) i else 0
  | .inr i, .inr j => if i=j then 1 else 0
  | _, _ => 0

structure Balanced (k : Fin d) (w : Ω → ℝ) (G : Ω → Noise d) : Prop where
  mass : ∑ a, w a = 1
  centered : ∀ i, (∑ a, w a * G a i) = 0
  cov : ∀ i j, (∑ a, w a * (G a i*G a j)) = gram k i j

variable {w : Ω → ℝ} {G : Ω → Noise d} {f g : Noise d → ℝ}

theorem Balanced.linear (hw : Balanced k w G) (hf : Linear f) :
    (∑ a, w a*f (G a)) = 0 := by
  have he (a : Ω) : w a*f (G a) = ∑ i, f (basis i)*(w a*G a i) := by
    rw [hf.expand,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  simp only [he]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum,hw.centered,mul_zero,Finset.sum_const_zero]

theorem Balanced.quadratic (hw : Balanced k w G) (hf : Linear f) (hg : Linear g) :
    (∑ a, w a*f (G a)*g (G a)) =
      ∑ i, ∑ j, f (basis i)*g (basis j)*gram k i j := by
  have he (a : Ω) : w a*f (G a)*g (G a) =
      ∑ i, ∑ j, f (basis i)*g (basis j)*(w a*(G a i*G a j)) := by
    rw [hf.expand,Finset.mul_sum,Finset.sum_mul,hg.expand]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [he]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum,hw.cov]

#print axioms Balanced.linear
#print axioms Balanced.quadratic

end Increment
end
end Landau.Sharp
