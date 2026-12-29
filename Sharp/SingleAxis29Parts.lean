module
public import Sharp.SingleAxis29Rotate
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace SingleAxis
variable {d : ℕ}

open Flex (Mat)
open Hinge (Coefs)
open scoped Matrix
variable {q : ℕ} {w v : Coefs} {a b c l m : ℝ}
variable (k : Fin (q+1)) (i j u : Fin q)

def join (k : Fin (q+1)) (a : ℝ) (g : Fin q → ℝ) : Space (q+1) :=
  k.insertNth a g

theorem join_hot (a : ℝ) (g : Fin q → ℝ) : join k a g k = a :=
  Fin.insertNth_apply_same _ _ _

theorem join_cold (a : ℝ) (g : Fin q → ℝ) :
    join k a g (k.succAbove i) = g i :=
  Fin.insertNth_apply_succAbove _ _ _ _

def block (k : Fin (q+1)) (a : ℝ) (g : Fin q → ℝ) (C : Fin q → Fin q → ℝ) :
    Mat (q+1) :=
  Matrix.of (k.insertNth (join k a g) (fun i => join k (g i) (C i)))

variable (x : ℝ) (g : Fin q → ℝ) (C : Fin q → Fin q → ℝ)
theorem block_hh : block k x g C k k = x := by
  simp only [block,Matrix.of_apply,Fin.insertNth_apply_same,join_hot]

theorem block_hc : block k x g C k (k.succAbove i) = g i := by
  simp only [block,Matrix.of_apply,Fin.insertNth_apply_same,join_cold]

theorem block_ch : block k x g C (k.succAbove i) k = g i := by
  simp only [block,Matrix.of_apply,Fin.insertNth_apply_succAbove,join_hot]

theorem block_cc : block k x g C (k.succAbove i) (k.succAbove j) = C i j := by
  simp only [block,Matrix.of_apply,Fin.insertNth_apply_succAbove,join_cold]

theorem block_zero :
    block k 0 0 0 = 0 := by
  ext a b
  rcases Fin.eq_self_or_eq_succAbove k a with ha|⟨i,ha⟩ <;> subst a <;>
    rcases Fin.eq_self_or_eq_succAbove k b with hb|⟨j,hb⟩ <;> subst b <;>
    simp only [block_hh,block_hc,block_ch,block_cc,Pi.zero_apply,Matrix.zero_apply]

#print axioms block_zero

end SingleAxis
end
end Landau.Sharp
