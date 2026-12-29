module
public import Sharp.Loom29Jet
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
/-- Separating the order-two coefficient exposes exactly the mean
drift and pair contractions. -/
def quadratic (b : ι → ℝ) (c : ι → ι → ℝ) : List ι → ℝ
  | [] => 0
  | i::l => b i*(l.map x).prod + first x (c i) l + x i*quadratic b c l

def drift (w : Ω → ℝ) (Q : Ω → ι → ℝ) (i : ι) := ∑ u, w u*Q u i
def pair (w : Ω → ℝ) (P : Ω → ι → ℝ) (i j : ι) := ∑ u, w u*P u i*P u j

theorem rest_zero (l : List ι) (w : Ω → ℝ) (P Q : Ω → ι → ℝ) :
    (∑ u, w u*rest x (P u) (Q u) 0 l) =
    quadratic x (drift w Q) (pair w P) l := by
  induction l with
  | nil => simp [rest,quadratic]
  | cons i l ih =>
    have ha : first x (pair w P i) l = ∑ u, w u*P u i*first x (P u) l :=
      (first_sum x l (fun u => w u*P u i) P).symm
    rw [quadratic,ha,← ih,drift]
    simp only [rest,shift,zero_mul,add_zero,mul_add,Finset.sum_add_distrib,
      Finset.mul_sum,Finset.sum_mul]
    congr 1
    · congr 1
      · exact Finset.sum_congr rfl fun _ _ => by ring
      · exact Finset.sum_congr rfl fun _ _ => by ring
    · exact Finset.sum_congr rfl fun _ _ => by ring

theorem full_sum (l : List ι) (s : ℝ) (w : Ω → ℝ) (P Q : Ω → ι → ℝ)
    (hw : ∑ u, w u = 1) (hp : ∀ i, ∑ u, w u*P u i = 0) :
    (∑ u, w u*(l.map (shift x (P u) (Q u) s)).prod) =
      (l.map x).prod + s^2*∑ u, w u*rest x (P u) (Q u) s l := by
  simp only [expansion,mul_add,Finset.sum_add_distrib]
  rw [← Finset.sum_mul,hw,one_mul]
  have ho := first_centered x l w P hp
  have hs {a : ℝ} {f : Ω → ℝ} : (∑ u, w u*(a*f u)) = a*∑ u, w u*f u := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [hs (a:=s),hs (a:=s^2),ho,mul_zero,add_zero]

#print axioms rest_zero
#print axioms full_sum

end Loom
end
end Landau.Sharp
