module
public import Sharp.Poly28Space
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Dual

open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

variable {n m l : ℕ} {f g : Space d → ℝ} {i j : Fin d}

def opX (n : ℕ) (i j : Fin d) : Module.End ℝ (Trial d n) where
  toFun f := ⟨fun v => v i * D j f.val v, ((trial_poly f).deriv_coord j).2 i⟩
  map_add' f g := by
    apply Subtype.ext
    funext v
    change v i * D j (fun w => f.val w + g.val w) v = v i * D j f.val v + v i * D j g.val v
    rw [D_add j v (trial_poly f).smooth (trial_poly g).smooth, mul_add]
  map_smul' a f := by
    apply Subtype.ext
    funext v
    change v i * D j (fun w => a * f.val w) v = a * (v i * D j f.val v)
    rw [D_mul j v (f:=fun _ => a) contDiff_const (trial_poly f).smooth,D_const]
    ring

def opD (n : ℕ) (i : Fin d) : Module.End ℝ (Trial d n) where
  toFun f := ⟨D i f.val,(trial_poly f).dx i⟩
  map_add' f g := Subtype.ext (funext fun v =>
    D_add i v (trial_poly f).smooth (trial_poly g).smooth)
  map_smul' a f := by
    apply Subtype.ext
    funext v
    change D i (fun w => a * f.val w) v = a * D i f.val v
    rw [D_mul i v (f:=fun _ => a) contDiff_const (trial_poly f).smooth,D_const]
    ring

def opR (n : ℕ) (i j : Fin d) := opX n i j - opX n j i
def opΔ (n : ℕ) (i : Fin d) := (opD n i).comp (opD n i)

def field (d n : ℕ) : Module.End ℝ (Trial d n) :=
  (1/order d/2 : ℝ) • (∑ i, ∑ j, (opR n i j).comp (opR n i j)) - ∑ i, opX n i i

def op (n : ℕ) (M : Space d) : Module.End ℝ (Trial d n) :=
  (∑ i, M i • opΔ n i) + field d n

@[simp] theorem trial_sum {α : Type*} (s : Finset α) (f : α → Trial d n) (v : Space d) :
    (∑ i ∈ s, f i).val v = ∑ i ∈ s, (f i).val v := by
  rw [Submodule.coe_sum,Finset.sum_apply]

theorem opR_val (i j : Fin d) (f : Trial d n) :
    (opR n i j f).val = rot i j f.val := rfl

theorem op_val (M : Space d) (f : Trial d n) :
    (op n M f).val = Velocity.backward M f.val := by
  funext v
  simp only [op,field,LinearMap.add_apply,LinearMap.sum_apply,LinearMap.smul_apply,
    LinearMap.sub_apply,LinearMap.comp_apply,Submodule.coe_add,Submodule.coe_smul,
    Submodule.coe_sub,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,trial_sum,smul_eq_mul]
  simp only [opΔ,LinearMap.comp_apply]
  change (∑ i, M i * D i (D i f.val) v) +
    (1/order d/2 * (∑ i, ∑ j, rot i j (rot i j f.val) v) - ∑ i, v i * D i f.val v) = _
  rw [Velocity.backward,laplace_weights]
  unfold Velocity.euler half
  ring

#print axioms op_val

end Dual

end
end Landau.Sharp
