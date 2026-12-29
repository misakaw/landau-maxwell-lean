module
public import Sharp.Observation29Hidden
public import Sharp.Pearl29Mixed
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Observation
variable {d : ℕ}

open Landau.Sharp.Dual Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open Recursion (Index State mean cov)
open March (Readout)
open Seed (Wick)
open Flex (Mat)
open scoped Matrix BigOperators
variable {n m : ℕ} {f g : Space d → ℝ} {U : Readout d}
    {A B Q : Mat d} {Y x : Space d} {i j k : Fin d}
variable {z : Space d}
open Dual.SplitHeat Landau.Velocity.Walk
open March (Grid)
open Branch (Word)
open Roll (Sign Pair Draw)
open Hinge (course course_fixed zip position covariance)
open Recursion (marked model)
open Keel (skeleton)
open Vista (Strip)
variable {T δ ξ v : ℝ} {g : Grid T} {c : Word g.size (Pair d)}
    {σ : Word g.size (Sign d)} {G : ℕ → Grid T} {a : ℕ → ℝ}
open Vane (packet sequence)
open Beryl (orientation undo)
open Pearl (prior mismatch)
variable {p q : Space d → ℝ}

def observedTilt (k : Fin d) (x : Space d) (g : Grid T) (w : Word g.size (Draw d)) :=
  ((skeleton d g).path k x w g.size).2 / scale T

def priorTerm (k : Fin d) (x : Space d) (g : Grid T) (δ ξ : ℝ) (p : Space d → ℝ)
    (w : Word g.size (Draw d)) :=
  observedTilt k x g w *
    (visible k x g δ ξ w).eval (fun y => p ((orientation k g w)ᵀ *ᵥ y))

def mismatchTerm (k : Fin d) (x : Space d) (g : Grid T) (δ ξ : ℝ) (p q : Space d → ℝ)
    (w : Word g.size (Draw d)) :=
  (visible k x g δ ξ w).eval (fun y => (p y-q ((orientation k g w)ᵀ *ᵥ y))^2)

theorem prior_mean (k : Fin d) (x : Space d) (δ : ℝ) (G : ℕ → Grid T)
    (a : ℕ → ℝ) (j : ℕ) (p : Space d → ℝ) :
    prior (sequence k x δ G a j) (undo k x δ G a j) p =
      𝔼 w, priorTerm k x (G j) δ (a j) p w := by
  rw [Pearl.prior]
  simp only [mul_assoc]
  exact Branch.uniform (priorTerm k x (G j) δ (a j) p)

theorem mismatch_mean (k : Fin d) (x : Space d) (δ : ℝ) (G : ℕ → Grid T)
    (a : ℕ → ℝ) (j : ℕ) (p q : Space d → ℝ) :
    mismatch (sequence k x δ G a j) (undo k x δ G a j) p q =
      𝔼 w, mismatchTerm k x (G j) δ (a j) p q w :=
  Branch.uniform (mismatchTerm k x (G j) δ (a j) p q)

theorem priorTerm_eq (hd : 4 ≤ d) (hT : 0 < T) (k : Fin d) (x : Space d)
    (g : Grid T) (δ ξ : ℝ) (p : Space d → ℝ)
    (c : Word g.size (Pair d)) (σ : Word g.size (Sign d)) :
    priorTerm k x g δ ξ p (zip d _ (c,σ)) =
      Hinge.signal k x g c σ g.size * (hidden k x g δ ξ c σ).eval p := by
  have he : observedTilt k x g (zip d _ (c,σ)) = Hinge.signal k x g c σ g.size :=
    Hinge.signal_eq hd hT (skeleton d g) k x c σ (n:=g.size) le_rfl
  simp only [priorTerm,he,turn_eq,hidden,Moment.image,Moment.affine,zero_add]

theorem mismatchTerm_eq (k : Fin d) (x : Space d) (g : Grid T)
    (δ ξ : ℝ) (p q : Space d → ℝ)
    (c : Word g.size (Pair d)) (σ : Word g.size (Sign d)) :
    mismatchTerm k x g δ ξ p q (zip d _ (c,σ)) =
      (hidden k x g δ ξ c σ).eval (fun y => (p (turn k g c *ᵥ y)-q y)^2) := by
  have ho : turn k g c * (turn k g c)ᵀ = 1 := (turn_fixed _ _ _).orth
  simp only [mismatchTerm,turn_eq,hidden,Moment.image,Moment.affine,zero_add,
    Matrix.mulVec_mulVec,ho,Matrix.one_mulVec]

#print axioms prior_mean
#print axioms mismatch_mean
#print axioms priorTerm_eq
#print axioms mismatchTerm_eq

end Observation
end
end Landau.Sharp
