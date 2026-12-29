module
public import Sharp.March29Converge
public import Mathlib.Algebra.BigOperators.Ring.Finset
@[expose] public section
namespace Landau.Sharp
open Set Filter Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Loom

variable {ι Ω Λ : Type*} [Fintype Ω] [Fintype Λ]
  {n : ℕ} {s h : ℝ}
variable (x p q : ι → ℝ)
/-- The first coefficient and exact divided remainder of a product of
entries x + s p + s² q. The list is allowed to repeat an index. -/
def first : List ι → ℝ
  | [] => 0
  | i::l => p i*(l.map x).prod + x i*first l

def shift (s : ℝ) (i : ι) := x i + s*(p i+s*q i)

def rest (s : ℝ) : List ι → ℝ
  | [] => 0
  | i::l => q i*(l.map x).prod + (p i+s*q i)*first x p l +
      shift x p q s i*rest s l

theorem expansion (s : ℝ) (l : List ι) :
    (l.map (shift x p q s)).prod =
      (l.map x).prod + s*first x p l + s^2*rest x p q s l := by
  induction l with
  | nil => simp [first,rest]
  | cons i l ih =>
    rw [List.map_cons,List.prod_cons,ih,first,rest,List.map_cons,List.prod_cons,shift]
    ring

theorem first_zero (l : List ι) : first x 0 l = 0 := by
  induction l with
  | nil => rfl
  | cons i l ih => simp [first,ih]

theorem first_sum (l : List ι) (w : Ω → ℝ) (P : Ω → ι → ℝ) :
    (∑ u, w u*first x (P u) l) = first x (fun i => ∑ u, w u*P u i) l := by
  induction l with
  | nil => simp [first]
  | cons i l ih =>
    simp only [first,mul_add,Finset.sum_add_distrib,Finset.sum_mul,← ih,Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun _ _ => by ring
    · exact Finset.sum_congr rfl fun _ _ => by ring

theorem first_centered (l : List ι) (w : Ω → ℝ) (P : Ω → ι → ℝ)
    (hp : ∀ i, ∑ u, w u*P u i = 0) : (∑ u, w u*first x (P u) l) = 0 := by
  rw [first_sum,show (fun i => ∑ u, w u*P u i) = 0 from funext hp,first_zero]

theorem first_cont {E : Type*} [TopologicalSpace E] (l : List ι) {P : E → ι → ℝ}
    (hp : ∀ i, Continuous fun t => P t i) :
    Continuous (fun t => first x (P t) l) := by
  induction l with
  | nil => exact continuous_const
  | cons i l ih => exact ((hp i).mul continuous_const).add (continuous_const.mul ih)

theorem rest_cont {E : Type*} [TopologicalSpace E] (l : List ι) {P Q : E → ι → ℝ}
    {S : E → ℝ} (hp : ∀ i, Continuous fun t => P t i)
    (hq : ∀ i, Continuous fun t => Q t i) (hs : Continuous S) :
    Continuous (fun t => rest x (P t) (Q t) (S t) l) := by
  induction l with
  | nil => exact continuous_const
  | cons i l ih =>
    have h := (hp i).add (hs.mul (hq i))
    exact (((hq i).mul continuous_const).add (h.mul (first_cont x l hp))).add
      ((continuous_const.add (hs.mul h)).mul ih)

#print axioms expansion
#print axioms first_sum
#print axioms rest_cont

end Loom
end
end Landau.Sharp
