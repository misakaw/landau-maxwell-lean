module
public import Sharp.Increment29State
public import Sharp.Moment29Image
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
variable {D : ℕ} {f : Space D → State d} {p : Space d → ℝ}

theorem poly_slots (hf : ∀ i, Poly 1 (fun y => f y i)) (a : Slots (Slot d) n) :
    Poly n (fun y => atWord n (f y) a) := by
  induction n with
  | zero =>
    simp only [atWord,Finset.univ_eq_empty,Finset.prod_empty]
    exact Poly.const 0 1
  | succ n ih =>
    have he : (fun y => atWord (n+1) (f y) a) =
        fun y => f y (a 0)*atWord n (f y) (fun i => a i.succ) := by
      funext y
      exact Fin.prod_univ_succ (fun i => f y (a i))
    rw [he]
    simpa only [Nat.add_comm 1 n] using (hf (a 0)).mul (ih (fun i => a i.succ))

def word (a : Slots (Slot d) n) (s : ℝ) (x : Space d) :=
  atWord n (pack 1 s x) a

theorem word_poly (a : Slots (Slot d) n) (s : ℝ) : Poly n (word a s) := by
  refine poly_slots (f:=pack 1 s) ?_ a
  intro i
  cases i with
  | none => exact Poly.const _ _
  | some i =>
    cases i with
    | none => exact Poly.const _ _
    | some i => exact Poly.variable i

theorem heat_poly (k : Fin d) (b l r θ : ℝ) (u x : Space d) (hp : Poly n p) :
    Poly n (fun v => p (addHeat k b l r θ u v x)) := by
  let B := θ • Matrix.diagonal (temperature k l r)
  have he (v) : addHeat k b l r θ u v x =
      Moment.affine (x+θ • drift k b u x) B v := by
    rw [Moment.affine,show B = θ • Matrix.diagonal (temperature k l r) from rfl,
      Matrix.smul_mulVec,addHeat,smul_add,add_assoc]
    have hv : Matrix.diagonal (temperature k l r) *ᵥ v = diffusion k l r v := by
      funext i
      simp [Matrix.mulVec_diagonal,diffusion]
    rw [hv]
  simp_rw [he]
  exact Moment.poly_affine _ _ hp

theorem previous_poly (k : Fin d) (b l r θ : ℝ) (u v : Space d) (hp : Poly n p) :
    Poly n (fun x => p (addHeat k b l r θ u v x)) := by
  let A := (1 : Mat d) + Matrix.vecMulVec (e k) (θ • u)
  have he (x) : addHeat k b l r θ u v x =
      Moment.affine (θ • diffusion k l r v - (θ*b) • u) A x := by
    simp only [Moment.affine,A,Matrix.add_mulVec,Matrix.one_mulVec,
      Matrix.vecMulVec_mulVec,smul_dotProduct,smul_eq_mul]
    funext i
    simp only [addHeat,Pi.add_apply,Pi.smul_apply,smul_eq_mul,drift,Pi.sub_apply]
    change _ = _ + (x i + e k i * (θ * (u ⬝ᵥ x)))
    ring
  simp_rw [he]
  exact Moment.poly_affine _ _ hp

#print axioms word_poly
#print axioms heat_poly
#print axioms previous_poly

end Increment
end
end Landau.Sharp
