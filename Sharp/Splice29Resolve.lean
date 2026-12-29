module
public import Sharp.Splice29Factor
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
def replace (i j : Slot) (p : Slot → Slot) (l : Slot) :=
  if p l = i then j else p l

def resolve : List Link → (Slot → Slot) → ℕ × (Slot → Slot)
  | [],p => (0,p)
  | (i,j)::s,p =>
    if p i = p j then resolve s p
    else let b := resolve s (replace (p i) (p j) p)
         (b.1+1,b.2)

theorem replace_value (v : Draw q) (p : Slot → Slot) (i j : Slot) :
    Function.update v i (v j) ∘ p = v ∘ replace i j p := by
  funext l
  by_cases h : p l = i <;> simp [replace,h]

variable [NeZero q]

/-- An equality constraint between two distinct fresh samples
costs exactly one factor of 1/q. Redundant constraints cost nothing. -/
theorem resolve_avg (s : List Link) (p : Slot → Slot) (f : Draw q → ℝ) :
    (𝔼 v : Draw q, gates (v ∘ p) s * f (v ∘ p)) =
      (q:ℝ)⁻¹^(resolve s p).1*(𝔼 v : Draw q, f (v ∘ (resolve s p).2)) := by
  induction s generalizing p with
  | nil => simp [resolve,gates]
  | cons l s ih =>
    obtain ⟨i,j⟩ := l
    by_cases h : p i=p j
    · simp only [gates_cons,Function.comp_apply,h,diag,ite_true,one_mul,resolve]
      exact ih p
    have he := identify (p i) (p j) h (fun v => gates (v ∘ p) s*f (v ∘ p))
    simp_rw [replace_value] at he
    rw [ih] at he
    simp only [gates_cons,mul_assoc,resolve,ite_eq_right h,pow_succ']
    exact he

def switches : List Link → Equiv.Perm Slot
  | [] => Equiv.refl _
  | (i,j)::s => (Equiv.swap i j).trans (switches s)

def labels (e : Equiv.Perm Slot) : Equiv.Perm (Draw q) where
  toFun v := v ∘ e
  invFun v := v ∘ e.symm
  left_inv v := by ext; simp
  right_inv v := by ext; simp

omit [NeZero q] in
theorem relabel (e : Equiv.Perm Slot) (p : Slot → Slot) (f : Draw q → ℝ) :
    (𝔼 v : Draw q, f (v ∘ p)) = 𝔼 v : Draw q, f (v ∘ (e ∘ p)) :=
  (Fintype.expect_equiv (labels e) _ (fun v => f (v ∘ p)) (fun _ => rfl)).symm

#print axioms resolve_avg
#print axioms relabel

end Splice
end
end Landau.Sharp
