module
public import Sharp.Splice29Row
public import Sharp.LatticeFlow29Read
@[expose] public section
namespace Landau.Sharp
open Set Filter Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Splice

open Sill (State Data Coord view step drive drift gap slope diag edge gust wind)
open LatticeFlow (Bounded Coeff Motion Expansion Generates)
open scoped BigOperators
variable {q : ℕ}

open LatticeFlow (avg Law poly)
variable {ι κ : Type} {B : ι → Diagram}

variable [Fintype κ] {P : κ → State q} {W : ℝ → κ → ℝ} {x₀ : State q}
  {a t : ℝ} {c : ℝ → Data} {m : Diagram} {u : List (Ticket ι)}

def moments (P : κ → State q) (W : ℝ → κ → ℝ) (a : ℝ) (B : ι → Diagram)
    (t : ℝ) (i : ι) :=
  avg P W t ((B i).eval a)

theorem row_avg (z : List (Edge ι)) (d : Data) :
    avg P W t (fun x => applyRow q d (fun i => (B i).eval a x) z) =
      applyRow q d (moments P W a B t) z := by
  induction z with
  | nil => simp [avg,applyRow]
  | cons e z ih =>
    simp only [cons_row,avg,mul_add,Finset.sum_add_distrib] at ih ⊢
    rw [ih,moments,avg,Finset.mul_sum]
    exact congrArg (· + _) (Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _)

theorem initial (l : Law (poly view 4) (Sill.system q a c) x₀ P W)
    {i : ι} (h : validRow B (B i) u) :
    moments P W a B 0 i = (B i).eval a x₀ := by
  obtain ⟨hv,_⟩ := Bool.and_eq_true_iff.mp h
  exact l.start (Diagram.degree _ _ (of_decide_eq_true (Bool.and_eq_true_iff.mp hv).1))

theorem ode [NeZero q] (l : Law (poly view 4) (Sill.system q a c) x₀ P W)
    (ht : t ∈ Icc (0:ℝ) 1) {i : ι} (h : validRow B (B i) u) :
    HasDerivAt (fun r => moments P W a B r i)
      (applyRow q (c t) (moments P W a B t) (row (B i) u)) t := by
  obtain ⟨hv,_⟩ := Bool.and_eq_true_iff.mp h
  have hp : (B i).word.length ≤ 4 := of_decide_eq_true (Bool.and_eq_true_iff.mp hv).1
  have hd := l.deriv ht ((B i).degree a hp) ((B i).exact_gen a c t)
  have he : (B i).gen (q:=q) (c t) a =
      (fun x => applyRow q (c t) (fun j => (B j).eval a x) (row (B i) u)) :=
    funext fun x => generator_eq h a x (c t)
  rw [he,row_avg] at hd
  exact hd

#print axioms ode

end Splice
end
end Landau.Sharp
