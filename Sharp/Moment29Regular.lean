module
public import Sharp.Moment29Algebra
@[expose] public section
namespace Landau.Sharp
open Set Filter Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Moment

open Loom (Row Slots atWord)
open Recursion (Linear)
open scoped BigOperators
variable {ι α β : Type*} {n m : ℕ} {ξ : ℝ}
variable {V : Series ι} {K : ℕ → Integral ι} {a : ℕ → ℝ}
    {f g : Test ι} {P Q : Read ι}

def Regular (ξ : ℝ) (f : Test ι) : Prop := ∃ P, Computes ξ f P

theorem Regular.const (ξ c : ℝ) : Regular ξ (fun _ (_ : Row ι) => c) :=
  ⟨_,Computes.scalar continuousAt_const⟩

theorem Regular.scalar {c : ℝ → ℝ} (hc : ContinuousAt c ξ) :
    Regular ξ (fun t (_ : Row ι) => c t) := ⟨_,Computes.scalar hc⟩

theorem Regular.coord (ξ : ℝ) (i : ι) : Regular ξ (fun _ x => x i) :=
  ⟨_,Computes.coord ξ i⟩

theorem Regular.plus (hf : Regular ξ f) (hg : Regular ξ g) :
    Regular ξ (fun t x => f t x + g t x) :=
  ⟨_,hf.choose_spec.plus hg.choose_spec⟩

theorem Regular.minus (hf : Regular ξ f) (hg : Regular ξ g) :
    Regular ξ (fun t x => f t x - g t x) :=
  ⟨_,hf.choose_spec.minus hg.choose_spec⟩

theorem Regular.mul (hf : Regular ξ f) (hg : Regular ξ g) :
    Regular ξ (fun t x => f t x * g t x) :=
  ⟨_,hf.choose_spec.mul hg.choose_spec⟩

theorem Regular.div (hf : Regular ξ f) (c : ℝ) :
    Regular ξ (fun t x => f t x / c) := by
  simp only [div_eq_mul_inv]
  exact hf.mul (.const _ _)

theorem Regular.sum {F : α → Test ι} (s : Finset α) (hf : ∀ i, Regular ξ (F i)) :
    Regular ξ (fun t x => ∑ i ∈ s, F i t x) := by
  unfold Regular at hf
  choose U hu using hf
  exact ⟨_,Computes.sum s hu⟩

theorem Regular.total [Fintype α] {F : ℝ → Row ι → α → ℝ}
    (hf : ∀ i, Regular ξ (fun t x => F t x i)) :
    Regular ξ (fun t x => ∑ i, F t x i) :=
  Regular.sum (F:=fun i t x => F t x i) _ hf

def evaluate (ξ : ℝ) (f : Test ι) : Read ι := by
  classical
  exact if h : Regular ξ f then h.choose else fun _ => 0

theorem Regular.spec (hf : Regular ξ f) : Computes ξ f (evaluate ξ f) := by
  rw [evaluate,dite_eq_left hf]
  exact hf.choose_spec

theorem Regular.limit (hf : Regular ξ f) (hk : ∀ j, Linear (K j))
    (hv : Tracks K V) (ha : Tendsto a atTop (𝓝 ξ)) :
    Tendsto (fun j => K j (f (a j))) atTop (𝓝 (evaluate ξ f V)) :=
  hf.spec.limit hk hv ha

theorem Regular.diff (hf : Regular ξ f) (hk : ∀ j, Linear (K j))
    (hv : Tracks K 0) (ha : Tendsto a atTop (𝓝 ξ)) :
    Tendsto (fun j => K j (f (a j))) atTop (𝓝 0) := by
  rw [← hf.spec.zero]
  exact hf.limit hk hv ha

#print axioms Regular.spec
#print axioms Regular.diff

end Moment
end
end Landau.Sharp
