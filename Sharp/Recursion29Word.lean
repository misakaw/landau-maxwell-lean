module
public import Sharp.Loom29Average
public import Sharp.Branch29Run
@[expose] public section
namespace Landau.Sharp
open Set Filter Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Recursion

open Loom (Row Table Slots atWord applyTo)
open scoped BigOperators
variable {ι α β : Type*} {f g : Row ι → ℝ}
open March (Grid)
open Branch (Word run)
variable {Ω : Type} [Fintype Ω] [Nonempty Ω]
    [Fintype ι] [DecidableEq ι]
    {T : ℝ} {g₀ : Grid T} {P Q : ℕ → Ω → Table ι}
    {X : Word g₀.size Ω → ℕ → Row ι} {n : ℕ}
def uniform (Ω : Type) [Fintype Ω] (_ : Ω) := (Fintype.card Ω : ℝ)⁻¹

omit [Nonempty Ω] in
theorem uniform_formula (F : Ω → ℝ) :
    (∑ u, uniform Ω u * F u) = 𝔼 u, F u := by
  rw [Fintype.expect_eq_sum_div_card,div_eq_inv_mul,Finset.mul_sum]
  rfl

theorem uniform_mass (Ω : Type) [Fintype Ω] [Nonempty Ω] :
    ∑ u, uniform Ω u = 1 := by
  simpa only [mul_one,Fintype.expect_const] using uniform_formula (fun _ : Ω => (1:ℝ))

def moments {N : ℕ} (n : ℕ) (x : Word N Ω → ℕ → Row ι) (i : ℕ) (a : Slots ι n) :=
  𝔼 w, atWord n (x w i) a

def pathStep (g : Grid T) (P Q : ℕ → Ω → Table ι) (i : ℕ) (σ : Ω) (x : Row ι) :=
  applyTo (Loom.step (Real.sqrt (g.dt i)) (P i σ) (Q i σ)) x

def Paths (g : Grid T) (P Q : ℕ → Ω → Table ι)
    (X : Word g.size Ω → ℕ → Row ι) (z : Row ι) : Prop :=
  (∀ w, X w 0 = z) ∧ ∀ i, ∀ hi : i < g.size, ∀ w,
    X w (i+1) = pathStep g P Q i (w ⟨i,hi⟩) (X w i)

variable {z : Row ι}

omit [Fintype Ω] [Nonempty Ω] in
theorem Paths.agree (h : Paths g₀ P Q X z) (w : Word g₀.size Ω) {i : ℕ} (hi : i ≤ g₀.size) :
    X w i = run z (pathStep g₀ P Q) w i := by
  induction i with
  | zero => exact h.1 _
  | succ i ih =>
    rw [h.2 i hi w,Branch.succ _ _ _ hi,ih (Nat.le_of_succ_le hi)]

theorem Paths.init (h : Paths g₀ P Q X z) (n : ℕ) :
    moments n X 0 = atWord n z := by
  funext a
  simp only [moments,h.1,Fintype.expect_const]

theorem Paths.propagation (h : Paths g₀ P Q X z)
    (hp : ∀ i < g₀.size, Loom.aligned (uniform Ω) (P i)) (n : ℕ) :
    Loom.Propagates n g₀ (uniform Ω) P Q (moments n X) := by
  let Z (i : ℕ) (f : Row ι → ℝ) := 𝔼 w, f (X w i)
  have hr (i : ℕ) : Loom.Respects n (Z i) := by
    have hh := Loom.Respects.sum (Z:=fun w => fun f => f (X w i))
      (fun w => Loom.Respects.eval n (X w i)) (uniform (Word g₀.size Ω))
    simpa only [uniform_formula,Z] using hh
  refine Loom.propagate (Z:=Z) (fun i _ => hr i) hp ?_
  intro i hi a
  simp only [Z,h.agree _ hi,h.agree _ hi.le,uniform_formula]
  exact Branch.step_average z (pathStep g₀ P Q) hi (fun x => atWord n x a)

#print axioms uniform_mass
#print axioms Paths.propagation

end Recursion
end
end Landau.Sharp
