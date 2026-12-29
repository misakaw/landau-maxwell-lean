module
public import Sharp.Stage29Gaussian
public import Sharp.Roll29Simple
public import Sharp.Seed29Lift
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Stage
variable {d : ℕ}

open Flex (Mat)
open scoped Matrix
variable {A B Q : Mat d} {Y u z : Space d} {i j k : Fin d} {s t : ℝ}
open Seed
open March (Readout)
open Landau.Sharp.Dual
variable {n : ℕ} {f : Space d → ℝ} {r c : ℝ}
open Flex (HasMatDerivAt HasPointDerivAt mulVecPoint_hasDerivAt mulEntry_hasDerivAt)
open Roll (turn Simple)

structure State (d : ℕ) where
  m : Space d
  Q : Mat d

namespace State

variable (X : State d)

def out := read X.m X.Q

def move (A : Mat d) : State d := ⟨A *ᵥ X.m,A*X.Q*Aᵀ⟩

def spin (A : Mat d) (t : ℝ) := X.move (turn A t)

def drift (t : ℝ) : State d :=
  ⟨Real.exp (-t) • X.m,Real.exp (-2*t) • X.Q⟩

def inject (z : Space d) (t : ℝ) : State d :=
  ⟨X.m,X.Q + t • Matrix.diagonal (fun i => 2*z i)⟩

@[simp] theorem spin_zero (A : Mat d) : X.spin A 0 = X := by simp [spin,move]

@[simp] theorem drift_zero : X.drift 0 = X := by simp [drift]

@[simp] theorem inject_zero (z : Space d) : X.inject z 0 = X := by simp [inject]

theorem spin_dot (h : Simple A) (t : ℝ) :
    Evolves (fun s => (X.spin A s).m) (fun s => (X.spin A s).Q) A 0 t := by
  have hu : HasMatDerivAt (turn A) (A*turn A t) t := h.deriv t
  constructor
  · intro i
    have ht := mulVecPoint_hasDerivAt (turn A) (fun _ => X.m) _ 0 t hu
      (fun j => hasDerivAt_const _ _) i
    rw [Matrix.mulVec_zero,add_zero,← Matrix.mulVec_mulVec] at ht
    exact ht
  intro i j
  have ht : HasMatDerivAt (fun s => turn A s * X.Q) (A*turn A t*X.Q) t := by
    have hs := mulEntry_hasDerivAt (turn A) (fun _ => X.Q) _ 0 t hu
      (fun i j => hasDerivAt_const _ _)
    rw [mul_zero,add_zero] at hs
    exact hs
  have hr : HasMatDerivAt (fun s => (turn A s)ᵀ) (A*turn A t)ᵀ t :=
    fun i j => hu j i
  have hh := mulEntry_hasDerivAt _ _ _ _ _ ht hr i j
  have he : flowQ A 0 (X.spin A t).Q i j =
      (A * (X.spin A t).Q + (X.spin A t).Q * Aᵀ) i j := by
    simp [flowQ,Matrix.mul_apply]
  rw [he]
  simp only [spin,move,Matrix.transpose_mul,Matrix.mul_assoc] at hh ⊢
  exact hh

theorem drift_dot (t : ℝ) :
    Evolves (fun s => (X.drift s).m) (fun s => (X.drift s).Q) (-1) 0 t := by
  constructor
  · intro i
    have h := ((hasDerivAt_id' t).neg.exp).mul_const (X.m i)
    simp [drift,flowY,Matrix.one_apply] at h ⊢
    exact h
  intro i j
  have h := (((hasDerivAt_id' t).const_mul (-2)).exp).mul_const (X.Q i j)
  simp [drift,flowQ,Matrix.one_apply] at h ⊢
  convert h using 1
  ring

theorem inject_dot (z : Space d) (t : ℝ) :
    Evolves (fun s => (X.inject z s).m) (fun s => (X.inject z s).Q) 0 z t := by
  constructor
  · intro i
    simpa only [inject,flowY,Matrix.zero_apply,zero_mul,Finset.sum_const_zero] using
      hasDerivAt_const t (X.m i)
  intro i j
  have h := ((hasDerivAt_id' t).mul_const ((Matrix.diagonal (fun k => 2*z k)) i j)).const_add
    (X.Q i j)
  simpa only [inject,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,one_mul,flowQ,
    Matrix.zero_apply,zero_mul,mul_zero,Finset.sum_const_zero,zero_add,Matrix.diagonal_apply]
    using! h

end State

#print axioms State.spin_dot
#print axioms State.drift_dot
#print axioms State.inject_dot

end Stage
end
end Landau.Sharp
