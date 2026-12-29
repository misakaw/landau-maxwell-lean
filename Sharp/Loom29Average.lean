module
public import Sharp.Loom29Limit
@[expose] public section
namespace Landau.Sharp
open Set Filter Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Loom

variable {ι Ω Λ : Type*} [Fintype Ω] [Fintype Λ] [DecidableEq ι]
  {n : ℕ} {s h : ℝ}
  {w : Ω → ℝ} {P Q : Ω → Table ι}
open March (Grid)
variable {T : ℝ} {G : ℕ → Grid T} {g : Grid T}
variable [Fintype ι]
theorem step_word (n : ℕ) (w : Ω → ℝ) (P Q : Ω → Table ι) (s : ℝ) (x : Row ι)
    (a : Slots ι n) :
    (∑ u, w u * atWord n (applyTo (step s (P u) (Q u)) x) a) =
      applyTo (tensor n w P Q s) (atWord n x) a := by
  simp only [atWord_apply,applyTo,tensor,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  exact Finset.sum_comm

/-- Linear combinations of moments of one degree. A component fixed
at one can pad every polynomial of lower degree. -/
def test (c : Row (Slots ι n)) (x : Row ι) :=
  ∑ a, c a * atWord n x a

def Respects (n : ℕ) (Z : (Row ι → ℝ) → ℝ) :=
  ∀ c : Row (Slots ι n), Z (test c) = ∑ a, c a * Z (fun x => atWord n x a)

omit [DecidableEq ι] in
theorem Respects.eval (n : ℕ) (x : Row ι) : Respects n (fun f => f x) := fun _ => rfl

omit [DecidableEq ι] in
theorem Respects.sum {Z : Ω → (Row ι → ℝ) → ℝ} (hz : ∀ u, Respects n (Z u))
    (w : Ω → ℝ) : Respects n (fun f => ∑ u, w u*Z u f) := by
  intro c
  simp only [fun u => hz u c,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem propagate {R S : ℕ → Ω → Table ι} {Z : ℕ → (Row ι → ℝ) → ℝ}
    (hz : ∀ i, i < g.size → Respects n (Z i))
    (ha : ∀ i, i < g.size → aligned w (R i))
    (hs : ∀ i, i < g.size → ∀ a : Slots ι n,
      Z (i+1) (fun x => atWord n x a) =
        Z i (fun x => ∑ u, w u * atWord n
          (applyTo (step (Real.sqrt (g.dt i)) (R i u) (S i u)) x) a)) :
    Propagates n g w R S (fun i a => Z i (fun x => atWord n x a)) := by
  intro i hi
  refine ⟨ha i hi,funext fun a => ?_⟩
  refine (hs i hi a).trans ?_
  simp only [step_word]
  exact hz i hi (tensor n w (R i) (S i) (Real.sqrt (g.dt i)) a)

#print axioms propagate

end Loom
end
end Landau.Sharp
