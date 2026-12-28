module
public import Sharp.Poly28Spin
public import Sharp.Poly28Law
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

variable {M N : Space d} {S : Set ℝ} {F : ℝ → Scalar d}

theorem Jet.velocity {A : ℝ → Space d} (h : Jet S t F f)
    (hA : ∀ i, HasDerivWithinAt (fun t => A t i) (N i) S t) :
    Jet S t (fun r => Velocity.backward (A r) (F r))
      (fun v => Velocity.backward (A t) f v + heat N (F t) v) := by
  have hz := Jet.sum (F:=fun i u x => A u i * D i (D i (F u)) x)
    (f:=fun i x => N i * D i (D i (F t)) x + A t i * D i (D i f) x)
    Finset.univ fun i _ => ((h.dx i).dx i).scale (hA i)
  have he (A : Space d) (g : Scalar d) (v : Space d) :
      Velocity.backward A g v = Velocity.backward 0 g v + ∑ i, A i * D i (D i g) v := by
    rw [Velocity.backward,Velocity.backward,laplace_weights,laplace_weights]
    simp only [Pi.zero_apply,zero_mul,Finset.sum_const_zero]
    ring
  convert (h.frozen_op 0).add hz using 1
  · funext u x
    exact he _ _ _
  funext v
  rw [he,Finset.sum_add_distrib]
  unfold heat
  ring

theorem backward_zero (M : Space d) :
    Velocity.backward M 0 = 0 :=
  (op_val M (0 : Trial d 0)).symm.trans (by rw [map_zero]; rfl)

theorem backward_sub (M : Space d) (hf : Poly n f) (hg : Poly m g) :
    Velocity.backward M (fun v => f v-g v) =
      fun v => Velocity.backward M f v-Velocity.backward M g v := by
  let p : Trial d (max n m) := ⟨f,hf.mono (le_max_left _ _)⟩
  let q : Trial d (max n m) := ⟨g,hg.mono (le_max_right _ _)⟩
  have he := congrArg Subtype.val (map_sub (op _ M) p q)
  rw [op_val,Submodule.coe_sub,Submodule.coe_sub,op_val,op_val] at he
  exact he

theorem backward_scale (M : Space d) (hf : Poly n f) (a : ℝ) :
    Velocity.backward M (fun v => a * f v) =
      fun v => a * Velocity.backward M f v := by
  let p : Trial d n := ⟨f,hf⟩
  have he := congrArg Subtype.val (map_smul (op n M) a p)
  rw [op_val] at he
  change Velocity.backward M (fun v => a * f v) = a • (op n M p).val at he
  rw [op_val] at he
  exact he

theorem backward_total (M : Space d) {ι : Type*} (s : Finset ι)
    {F : ι → Scalar d} (h : ∀ i, Poly n (F i)) :
    Velocity.backward M (fun v => ∑ i ∈ s, F i v) =
      fun v => ∑ i ∈ s, Velocity.backward M (F i) v := by
  let p : ι → Trial d n := fun i => ⟨F i,h i⟩
  have he := congrArg Subtype.val (map_sum (op n M) p s)
  rw [op_val] at he
  have hh : (∑ i ∈ s, p i).val = fun v => ∑ i ∈ s, F i v :=
    funext fun v => trial_sum s p v
  rw [hh] at he
  rw [he]
  funext v
  rw [trial_sum]
  exact Finset.sum_congr rfl fun i _ => congrFun (op_val M (p i)) v

#print axioms Jet.velocity
#print axioms backward_sub
#print axioms backward_total

end Dual

end
end Landau.Sharp
