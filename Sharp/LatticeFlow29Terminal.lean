module
public import Sharp.LatticeFlow29Paths
public import Sharp.LatticeFlow29Compare
public import Sharp.LatticeFlow29Poly
public import Sharp.Moment29Pad
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace LatticeFlow
variable {d : ℕ}

open Loom (Row Slots atWord)
open Recursion (Index State)
open Moment (Tracks Computes Degree complete)
open Landau.Velocity Landau.Velocity.Atom Landau.Angular
open Landau.Dynamics Landau.Sharp.Dual Dual.SplitHeat
open Vista (hotAt coldAt)
open Landau.Velocity.Walk
open Roll (Sign)

variable {Ω ι σ ν : Type} [Fintype ι] [Fintype σ] {z : Space d} {k : Fin d}
  {T δ ξ : ℝ} {X : ℝ → Ω → State d} {Y : Motion Ω σ}
  {x : ι → Ω} {W : ℝ → ι → ℝ} {x₀ : Ω} {p : ν → Ω → ℝ}

theorem Bounded.word {a : Ω → Row ν} {μ : Type} {q : μ → Ω → ℝ}
    (ha : ∀ i, Bounded q 1 (fun y => a y i)) {n : ℕ} (s : Slots ν n) :
    Bounded q n (fun y => atWord n (a y) s) := by
  induction n with
  | zero => simpa [atWord] using Bounded.const q 0 1
  | succ n ih =>
    have h := (ha (s 0)).mul (ih (fun i => s (Fin.succ i)))
    rw [Nat.add_comm] at h
    simp only [atWord,Fin.prod_univ_succ]
    exact h

def Same (k : Fin d) (z : Space d) (T δ ξ : ℝ) (Y : Motion Ω σ)
    (X : ℝ → Ω → State d) (t : ℝ) : Prop :=
  let D := Recursion.positiveAt d T δ ξ t
  let b := hotAt δ T k z
  Match Y (Recursion.uniform (Sign d))
    (Recursion.sample k 1 (Recursion.leading k b D))
    (Recursion.sample k 1 (Recursion.trailing k b D)) X t

structure Model (k : Fin d) (z : Space d) (T δ ξ : ℝ) (p : ν → Ω → ℝ)
    (Y : Motion Ω σ) (x₀ : Ω) (X : ℝ → Ω → State d) : Prop where
  initial : X 0 x₀ = Recursion.beginAt (coldAt δ T k z)
  one : ∀ y, X 1 y .one = 1
  coords : ∀ t ∈ Icc (0:ℝ) 1, ∀ i, Bounded p 1 (fun y => X t y i)
  localStep : ∀ t ∈ Icc (0:ℝ) 1, Same k z T δ ξ Y X t

theorem Model.terminal (h : Model k z T δ ξ p Y x₀ X)
    (l : Law (poly p 4) Y x₀ x W) (hd : 4 ≤ d) (hT : 0 < T)
    (hδ : δ ∈ Icc (0:ℝ) (scale T)) (hξ : ξ ∈ Ioo (0:ℝ) 1) :
    tensor x W X 4 1 = Recursion.solution 4 k z T δ ξ 1 := by
  obtain ⟨_,h₀,hg⟩ := Recursion.solution_spec hd hT hδ hξ 4 k z
  have hc := Recursion.flow_cont hd hT hδ hξ 4 k (hotAt δ T k z)
  refine coincide (f:=tensor x W X 4) (g:=Recursion.solution 4 k z T δ ξ)
    hc ?_ hg ?_ (show (1:ℝ) ∈ Icc (0:ℝ) 1 from ⟨zero_le_one,le_rfl⟩)
  · intro t ht
    have ha := h.localStep t ht
    unfold Same at ha
    exact Match.equation ha l ht (fun a => Bounded.word (a:=X t) (h.coords t ht) a)
  rw [h₀,l.tensor_start (fun a => Bounded.word (a:=X 0)
    (h.coords 0 (left_mem_Icc.mpr zero_le_one)) a),h.initial]
  rfl

#print axioms Model.terminal

end LatticeFlow
end
end Landau.Sharp
