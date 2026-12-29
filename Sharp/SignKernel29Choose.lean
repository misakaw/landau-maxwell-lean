module
public import Sharp.SignKernel29Affine
public import Sharp.Increment29Slot
public import Sharp.Quadrature29Covariance
public import Sharp.Seed29Mixture
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace SignKernel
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
    {x u z : Space d}
open Increment (pack State addHeat temperature diffusion drift)
open Seed (Wick)
open March (Readout)
open Reference (shear transition Parameters)
open Quadrature (standard Node weight)
open Moment (image affine)
variable {X : Parameters d} {U : Readout d} {p : Space d → ℝ} {s : ℝ}

def Valid (X : Parameters d) := ∃ U, Wick U X.1 X.2

/-- Recovery on the polynomial test space; no matrix inversion is used. -/
def read (X : Parameters d) : Readout d := by
  classical
  exact if h : Valid X then h.choose else Seed.atom 0

theorem Valid.wick (hX : Valid X) : Wick (read X) X.1 X.2 := by
  simp only [read,dite_eq_left hX]
  exact hX.choose_spec

theorem Valid.after (hX : Valid X) (k : Fin d) (b θ : ℝ) (u : Space d)
    (ha : 0 ≤ 2*r+l/(1+beta d)) : Valid (transition k b l r θ u X) :=
  ⟨_,next_wick k b θ u ha hX.wick⟩

theorem read_zero (x : Space d) (hp : Poly n p) :
    (read (x,(0 : Mat d))).eval p = p x :=
  Seed.uniqueness (Valid.wick (X:=(x,0)) ⟨_,Seed.atom_wick x⟩) (Seed.atom_wick x) hp

theorem Valid.read_step (hX : Valid X) (k : Fin d) (b θ : ℝ) (u : Space d)
    (ha : 0 ≤ 2*r+l/(1+beta d)) (hp : Poly n p) :
    (read (transition k b l r θ u X)).eval p = (read X).eval
      (fun y => ∑ v : Node d n, weight d n v*p (addHeat k b l r θ u v.val y)) := by
  rw [Seed.uniqueness (hX.after k b θ u ha).wick (next_wick k b θ u ha hX.wick) hp,
    evaluation]
  congr 1
  funext y
  exact (Quadrature.integrate n (by omega) (Increment.heat_poly k b l r θ u y hp)).symm

theorem Valid.average (hX : Valid X) (k : Fin d) (b θ : ℝ) (u : Space d)
    (ha : 0 ≤ 2*r+l/(1+beta d)) (hp : Poly n p) :
    (read (transition k b l r θ u X)).eval p =
      ∑ v : Node d n, weight d n v*(read X).eval
        (fun y => p (addHeat k b l r θ u v.val y)) := by
  rw [hX.read_step k b θ u ha hp]
  exact Seed.lin_comb _ _ (F:=fun v : Node d n => fun y =>
    p (addHeat k b l r θ u v.val y))
    (fun v => Increment.previous_poly k b l r θ u v.val hp)

#print axioms Valid.average

end SignKernel
end
end Landau.Sharp
