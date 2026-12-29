module
public import Sharp.Loom29Average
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
/-- Tests which are homogeneous linear in the row coordinates. -/
structure Linear (f : Row ι → ℝ) : Prop where
  add : ∀ x y, f (x+y) = f x + f y
  scale : ∀ t : ℝ, ∀ x, f (t • x) = t*f x

theorem Linear.zero : Linear (fun _ : Row ι => (0:ℝ)) :=
  ⟨fun _ _ => (add_zero _).symm,fun _ _ => (mul_zero _).symm⟩

theorem Linear.coord (i : ι) : Linear (fun x : Row ι => x i) :=
  ⟨fun _ _ => rfl,fun _ _ => rfl⟩

theorem Linear.plus (hf : Linear f) (hg : Linear g) :
    Linear (fun x => f x + g x) := by
  constructor
  · intro x y; rw [hf.add,hg.add];ring
  intro t x
  rw [hf.scale,hg.scale,mul_add]

theorem Linear.minus (hf : Linear f) (hg : Linear g) :
    Linear (fun x => f x - g x) := by
  constructor
  · intro x y; rw [hf.add,hg.add];ring
  intro t x
  rw [hf.scale,hg.scale,mul_sub]

theorem Linear.left (hf : Linear f) (c : ℝ) : Linear (fun x => c*f x) := by
  constructor
  · intro x y; rw [hf.add,mul_add]
  intro t x
  rw [hf.scale,mul_left_comm]

theorem Linear.right (hf : Linear f) (c : ℝ) : Linear (fun x => f x*c) := by
  constructor
  · intro x y; rw [hf.add,add_mul]
  intro t x
  rw [hf.scale,mul_assoc]

theorem Linear.sum [Fintype α] {h : Row ι → α → ℝ}
    (hh : ∀ i, Linear (fun x => h x i)) :
    Linear (fun x => ∑ i, h x i) := by
  constructor
  · intro x y
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => (hh i).add _ _
  intro t x
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => (hh i).scale _ _

def Linear.map (hf : Linear f) : Row ι →ₗ[ℝ] ℝ where
  toFun := f
  map_add' := hf.add
  map_smul' := hf.scale

variable [DecidableEq ι] [Fintype ι]

def basis (i : ι) : Row ι := Pi.single i 1

theorem expansion (x : Row ι) : (∑ i, x i • basis i) = x := by
  funext j
  simp [basis,Finset.sum_apply,Pi.single_apply]

theorem Linear.expand (hf : Linear f) (x : Row ι) :
    f x = ∑ i, f (basis i)*x i := by
  change hf.map x = _
  conv_lhs => rw [← expansion x,map_sum]
  exact Finset.sum_congr rfl fun i _ => (hf.scale _ _).trans (mul_comm _ _)

def table (F : Row ι → Row ι) (i j : ι) := F (basis j) i

theorem eval_table {F : Row ι → Row ι} (h : ∀ i, Linear (fun x => F x i))
    (x : Row ι) : applyTo (table F) x = F x :=
  funext fun i => ((h i).expand x).symm

theorem eval_step {P Q : Row ι → Row ι} (hp : ∀ i, Linear (fun x => P x i))
    (hq : ∀ i, Linear (fun x => Q x i)) (s : ℝ) (x : Row ι) :
    applyTo (Loom.step s (table P) (table Q)) x = x + s • P x + s^2 • Q x := by
  have he : Loom.step s (table P) (table Q) =
      Loom.eye + s • table P + s^2 • table Q := by
    funext i j
    simp only [Loom.step,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  rw [he,← Loom.action_eq,map_add,map_add,map_smul,map_smul,_root_.add_apply,
    _root_.add_apply,_root_.smul_apply,_root_.smul_apply,Loom.action_eq,
    Loom.action_eq,Loom.action_eq,Loom.eye_apply,eval_table hp,eval_table hq]

#print axioms Linear.expand
#print axioms eval_step

end Recursion
end
end Landau.Sharp
