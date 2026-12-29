module
public import Sharp.LatticeFlow29Motion
public import Sharp.Loom29Power
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
@[expose] public section
namespace Landau.Sharp
open Set Filter Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace LatticeFlow

variable {Ω ι σ : Type} {f g h : Ω → ℝ} {t : ℝ}
  {p : ι → Ω → ℝ} {Y : Motion Ω σ} {n m : ℕ}

def letter (p : ι → Ω → ℝ) : Option ι → Ω → ℝ
  | none => fun _ => 1
  | some i => p i

def poly (p : ι → Ω → ℝ) (n : ℕ) : Submodule ℝ (Ω → ℝ) :=
  Submodule.span ℝ (range (fun w : Fin n → Option ι => fun x => ∏ i, letter p (w i) x))

def Bounded (p : ι → Ω → ℝ) (n : ℕ) (f : Ω → ℝ) := f ∈ poly p n

instance [Finite ι] (n : ℕ) : FiniteDimensional ℝ (poly p n) :=
  FiniteDimensional.span_of_finite ℝ (finite_range _)

namespace Bounded
theorem letter_mem (p : ι → Ω → ℝ) (i : ι) : Bounded p 1 (p i) := by
  apply Submodule.subset_span
  exact ⟨fun _ => some i,by ext; simp [letter]⟩

theorem const (p : ι → Ω → ℝ) (n : ℕ) (a : ℝ) : Bounded p n (fun _ => a) := by
  have h : (fun _ => (1 : ℝ)) ∈ poly p n :=
    Submodule.subset_span ⟨fun _ => none,by ext; simp [letter]⟩
  simpa only [Bounded,Pi.smul_def,smul_eq_mul,mul_one] using (poly p n).smul_mem a h

theorem add (hf : Bounded p n f) (hg : Bounded p n g) :
    Bounded p n (fun x => f x + g x) := (poly p n).add_mem hf hg

theorem sub (hf : Bounded p n f) (hg : Bounded p n g) :
    Bounded p n (fun x => f x - g x) := (poly p n).sub_mem hf hg

theorem scale (hf : Bounded p n f) (a : ℝ) :
    Bounded p n (fun x => a*f x) := (poly p n).smul_mem a hf

theorem sum {κ : Type*} {F : κ → Ω → ℝ} (s : Finset κ) (h : ∀ i, Bounded p n (F i)) :
    Bounded p n (fun x => ∑ i ∈ s, F i x) := by
  have hi : ∑ i ∈ s, F i ∈ poly p n := (poly p n).sum_mem fun i _ => h i
  rwa [show (fun x => ∑ i ∈ s, F i x) = ∑ i ∈ s, F i by ext; simp]

theorem mul (hf : Bounded p n f) (hg : Bounded p m g) :
    Bounded p (n+m) (fun x => f x*g x) := by
  change f*g ∈ poly p (n+m)
  unfold Bounded poly at hf hg
  induction hf,hg using Submodule.span_induction₂ with
  | mem_mem _ _ h k =>
    obtain ⟨a,rfl⟩ := h
    obtain ⟨b,rfl⟩ := k
    apply Submodule.subset_span
    refine ⟨Fin.append a b,?_⟩
    ext y
    simp only [Pi.mul_apply,Fin.prod_univ_add,Fin.append_left,Fin.append_right]
  | zero_left => simp
  | zero_right => simp
  | add_left _ _ _ _ _ _ h k =>
    rw [add_mul]
    exact (poly _ _).add_mem h k
  | add_right _ _ _ _ _ _ h k =>
    rw [mul_add]
    exact (poly _ _).add_mem h k
  | smul_left a _ _ _ _ h =>
    rw [smul_mul_assoc]
    exact (poly _ _).smul_mem a h
  | smul_right a _ _ _ _ h =>
    rw [mul_smul_comm]
    exact (poly _ _).smul_mem a h

theorem mono (hf : Bounded p n f) (hn : n ≤ m) : Bounded p m f := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
  simpa only [mul_one] using hf.mul (const p m 1)

end Bounded

theorem regular_prod {κ : Type*} {F : κ → Ω → ℝ} (s : Finset κ)
    (h : ∀ i, Regular Y (F i)) : Regular Y (fun x => ∏ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Regular.const Y 1
  | @insert i s hnot ih => simp only [Finset.prod_insert hnot]; exact (h i).mul ih

theorem regular_poly (h : ∀ i, Regular Y (p i)) (n : ℕ) : poly p n ≤ smooth Y := by
  apply Submodule.span_le.mpr
  rintro _ ⟨w,rfl⟩
  refine regular_prod Finset.univ (F:=fun i => letter p (w i)) fun i => ?_
  cases w i with
  | none => exact Regular.const _ _
  | some j => exact h j

#print axioms Bounded.mul
#print axioms regular_poly

end LatticeFlow
end
end Landau.Sharp
