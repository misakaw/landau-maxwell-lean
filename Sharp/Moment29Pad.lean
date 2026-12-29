module
public import Sharp.Moment29Degree
public import Sharp.Moment29Paths
public import Sharp.Flux29Even
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Moment
variable {d : ℕ}

open Recursion (Index State jet marked model)
open Loom (Row Table Slots atWord applyTo)
open scoped BigOperators
variable {ι α β : Type*} {f g : Row ι → ℝ}
open Flex (Mat)
open Roll (Sign)
open Hinge (Fixed pull)
open scoped Matrix
variable {O A B : Mat d} {k i j : Fin d} {x u : Space d}
    {F : Space d → ℝ}
open March (Grid)
open Branch (Word)
open Roll (Pair)
open Hinge (course course_fixed node root)
variable {T r : ℝ} {G : ℕ → Grid T}
    {C : ∀ n, Word (G n).size (Pair d)}
    {φ i₀ : ℕ → ℕ}
variable {ξ δ : ℝ} {a : ℕ → ℝ}
open Landau.Sharp.Dual Dual.SplitHeat Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open Landau.Velocity.Walk
open Hinge (Coefs atStep stepSlope gain relative_mem)
open Intrinsic (entries variation initial)
variable {v : ℝ} {z : Space d} {θ : ℝ}
open Vista (hotAt coldAt)
open Hinge (direction position covariance dotPosition dotCovariance signal signalStep
    moves dotMoves shifts dotShifts heats dotHeats pushed)
variable {g : Grid T} {c : Word g.size (Pair d)} {σ : Word g.size (Sign d)}
    {B₁ : Read (Index d)} {F₁ : Test (Index d)} {n : ℕ}
open Recursion (Tensor)
variable {N : ℕ}

def pad (N : ℕ) (s : Slots (Index d) n) (i : Fin N) : Index d :=
  if h : i.val < n then s ⟨i,h⟩ else .one

def complete (V : Tensor d N) : Series (Index d) :=
  fun _ s => V (pad N s)

theorem pad_value {X : State d} (hx : X .one = 1) (h : n ≤ N) (s : Slots (Index d) n) :
    atWord N X (pad N s) = atWord n X s := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le h
  have hl (i : Fin n) : pad (n+l) s (Fin.castAdd l i) = s i := by
    rw [pad,dite_eq_left (show (Fin.castAdd l i).val < n from i.isLt)]
    rfl
  have hr (i : Fin l) : pad (n+l) s (Fin.natAdd n i) = .one := by
    rw [pad,dite_eq_right (by simp)]
  rw [atWord,Fin.prod_univ_add]
  simp only [hl,hr,hx,Finset.prod_const_one,mul_one]
  rfl

theorem terminal_pad (hd : 4 ≤ d) (hT : 0 < T) (hδ : δ ∈ Icc (0:ℝ) (scale T))
    (hξ : ξ ∈ Ioo (0:ℝ) 1) (k : Fin d) (x : Space d)
    (h : n ≤ N) (s : Slots (Index d) n) :
    terminal k x T δ ξ N (pad N s) = terminal k x T δ ξ n s := by
  let G := Flux.regular hT.le
  let C : ∀ j, Word (G j).size (Pair d) := fun _ _ => (k,k)
  have hh := ordinary hd hT hδ (Flux.regular_fine hT.le) hξ
    (a:=fun _ => ξ) tendsto_const_nhds k C x
  refine tendsto_nhds_unique ((hh _ (pad N s)).congr ?_) (hh n s)
  intro m
  exact Finset.expect_congr rfl fun σ _ =>
    pad_value (X:=lastJet k (G m) (C m) x δ ξ σ) rfl h s

theorem Degree.complete_eq {P : Read (Index d)} (hp : Degree N P)
    (hd : 4 ≤ d) (hT : 0 < T) (hδ : δ ∈ Icc (0:ℝ) (scale T))
    (hξ : ξ ∈ Ioo (0:ℝ) 1) (k : Fin d) (x : Space d) :
    P (complete (Recursion.solution N k x T δ ξ 1)) = P (terminal k x T δ ξ) :=
  hp fun _ h s => terminal_pad hd hT hδ hξ k x h s

#print axioms terminal_pad
#print axioms Degree.complete_eq

end Moment
end
end Landau.Sharp
