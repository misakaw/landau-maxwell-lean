module
public import Sharp.Coins29Symmetry
@[expose] public section
namespace Landau.Sharp
open Set
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Branch
variable {d : ℕ}

open scoped BigOperators
variable {Ω : Type*} {X : Type*} {N i : ℕ}

abbrev Word (N : ℕ) (Ω : Type*) := Fin N → Ω

def run (x : X) (step : ℕ → Ω → X → X) (w : Word N Ω) : ℕ → X
  | 0 => x
  | i+1 => if hi : i < N then step i (w ⟨i,hi⟩) (run x step w i) else run x step w i

variable (x : X) (step : ℕ → Ω → X → X)

theorem succ (w : Word N Ω) (hi : i < N) :
    run x step w (i+1) = step i (w ⟨i,hi⟩) (run x step w i) := by
  rw [run,dite_eq_left hi]

theorem same_past {j : Fin N} (w : Word N Ω) (y : Ω) (hi : i ≤ j.val) :
    run x step (Function.update w j y) i = run x step w i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have h : i < N := lt_of_le_of_lt (Nat.le_of_succ_le hi) j.isLt
    have hn : (⟨i,h⟩ : Fin N) ≠ j := by
      intro he
      have hh := congrArg Fin.val he
      change i = j.val at hh
      omega
    rw [succ _ _ _ h,succ _ _ _ h,Function.update_of_ne hn,ih (Nat.le_of_succ_le hi)]

def refresh (j : Fin N) : Equiv.Perm (Word N Ω × Ω) := by
  let f := fun p : Word N Ω × Ω => (Function.update p.1 j p.2,p.1 j)
  have h : ∀ x, f (f x) = x := by
    rintro ⟨w,u⟩
    simp [f]
  exact ⟨f,f,h,h⟩

variable [Fintype Ω] [Nonempty Ω]

theorem expect_product {α β : Type*} [Fintype α] [Fintype β] (f : α × β → ℝ) :
    (𝔼 p, f p) = 𝔼 a, 𝔼 b, f (a,b) := Finset.expect_product _ _ f

theorem step_average (hi : i < N) (g : X → ℝ) :
    (𝔼 w : Word N Ω, g (run x step w (i+1))) =
      𝔼 w : Word N Ω, 𝔼 u, g (step i u (run x step w i)) := by
  let j : Fin N := ⟨i,hi⟩
  have he : (𝔼 p : Word N Ω × Ω, g (run x step p.1 (i+1))) =
      𝔼 p : Word N Ω × Ω, g (step i p.2 (run x step p.1 i)) := by
    refine Fintype.expect_equiv (refresh j) _ _ ?_
    rintro ⟨w,u⟩
    change g (run x step w (i+1)) =
      g (step i (w j) (run x step (Function.update w j u) i))
    rw [succ _ _ _ hi,same_past _ _ _ _ (show i ≤ j.val from le_rfl)]
  simpa only [expect_product,Fintype.expect_const] using he

#print axioms step_average

end Branch
end
end Landau.Sharp
