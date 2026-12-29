module
public import Sharp.SingleAxis29Shape
public import Sharp.LatticeFlow29Terminal
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace SingleAxis
variable {d : ℕ}

open Landau.Velocity.Atom Landau.Velocity.Walk
open Recursion (Linear Index State LinMat swing bend basis)
open Matrix (vecMulVec)
open Flex (Mat)
open Hinge (Coefs diag carry pushed)
open scoped Matrix BigOperators
variable {q : ℕ} {k i j : Fin (q+1)} {A B : Mat (q+1)} {x u : Space (q+1)}
  {F G : Space (q+1) → ℝ} {w v : Coefs} {a θ : ℝ}
open Recursion (first second mean cov velocity rate)
open LatticeFlow (Motion Coeff Same Match)
open Loom (applyTo)
open Roll (Sign)
variable {Ω : Type} {T δ ξ t : ℝ} {z : Space (q+1)} {Y : Motion Ω (Fin q)}
    {X : ℝ → Ω → State (q+1)}

def noise (k : Fin (q+1)) (a : ℝ) (w v : Coefs) (Z : State (q+1)) (u : Fin q) :=
  first k a w v 0 (axis k u) Z

def drift (k : Fin (q+1)) (a : ℝ) (w v : Coefs) (Z : State (q+1))
    (i : Index (q+1)) := 𝔼 u, second k a w v 0 (axis k u) Z i

theorem averaged_pair [NeZero q] (k : Fin (q+1)) (a : ℝ) (w v : Coefs)
    (Z : State (q+1)) (i j : Index (q+1)) :
    Loom.pair (Recursion.uniform (Sign (q+1)))
      (fun s => applyTo (Recursion.sample k 1 (Recursion.leading k a (0,w,v,0)) s) Z) i j =
    Loom.pair (Recursion.uniform (Fin q)) (noise k a w v Z) i j := by
  rw [Recursion.sample_one]
  simp only [Loom.pair,mul_assoc (Recursion.uniform _ _),Recursion.uniform_formula,
    Recursion.leading,Recursion.eval_table (Recursion.first_linear _ _ _ _ _ _)]
  exact exact_pair (Nat.pos_of_ne_zero (NeZero.ne q))
    (Recursion.noise_linear k a w v 0 Z i) (Recursion.noise_linear k a w v 0 Z j) k

theorem averaged_drift [NeZero q] (k : Fin (q+1)) (a : ℝ) (w v : Coefs)
    (Z : State (q+1)) (i : Index (q+1)) :
    Loom.drift (Recursion.uniform (Sign (q+1)))
      (fun s => applyTo (Recursion.sample k 1 (Recursion.trailing k a (0,w,v,0)) s) Z) i =
      drift k a w v Z i := by
  rw [Recursion.sample_one]
  simp only [Loom.drift,Recursion.uniform_formula,Recursion.trailing,
    Recursion.eval_table (Recursion.second_linear _ _ _ _ _ _)]
  exact second_exact (Nat.pos_of_ne_zero (NeZero.ne q)) k a w v Z i

/-- Conditions at a single path time, with one deterministic cold
coordinate in the noise. -/
def Fits (Y : Motion Ω (Fin q)) (X : ℝ → Ω → State (q+1)) (t : ℝ)
    (k : Fin (q+1)) (a : ℝ) (w v : Coefs) : Prop :=
  ∃ B D : Ω → State (q+1),
    (∀ y i, Coeff Y t y (fun p => X t p i) (fun u => noise k a w v (X t y) u i)
      (fun _ => B y i)) ∧
    (∀ y i, HasDerivAt (fun s => X s y i) (D y i) t) ∧
    (∀ y i, drift k a w v (X t y) i = B y i + D y i)

theorem same [NeZero q] (hu : Y.weight = Recursion.uniform (Fin q))
    (h : Fits Y X t k (Vista.hotAt δ T k z)
      (Intrinsic.entries (q+1) (δ/scale T) ξ t 0) (Intrinsic.variation (q+1) (δ/scale T) ξ t 0)) :
    Same k z T δ ξ Y X t := by
  obtain ⟨B,D,hb,hd,he⟩ := h
  let R := fun y => noise k (Vista.hotAt δ T k z)
    (Intrinsic.entries (q+1) (δ/scale T) ξ t 0)
    (Intrinsic.variation (q+1) (δ/scale T) ξ t 0) (X t y)
  refine ⟨R,fun y _ => B y,D,hb,hd,?_,?_⟩
  · intro y i
    have hs : Loom.drift (Recursion.uniform (Fin q)) (fun _ => B y) i = B y i := by
      rw [Loom.drift,← Finset.sum_mul,Recursion.uniform_mass,one_mul]
    rw [hu,hs,← he]
    exact averaged_drift _ _ _ _ _ _
  intro y i j
  rw [hu]
  exact averaged_pair _ _ _ _ _ _ _

#print axioms same

end SingleAxis
end
end Landau.Sharp
