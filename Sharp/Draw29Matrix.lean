module
public import Sharp.Draw29Scale
public import Sharp.Increment29Span
public import Sharp.Increment29Evolution
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Draw
variable {d : ℕ}

open Landau.Sharp.Dual Dual.SplitHeat Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open Landau.Velocity.Walk
open March (Grid)
open Flex (Mat)
open BeamModel (beta)
open Loom (Row Table Slots atWord applyTo)
open Recursion (Linear basis)
open scoped Matrix BigOperators
variable {k i j : Fin d} {n N : ℕ} {r l b h θ : ℝ}
    {x u z : Space d}
open Increment (State Slot pack view update field drivers number expand)
open Quadrature (law Node weight)
open ProbabilityTheory
open scoped NNReal
variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ mΩ} {B : Axis d → ℝ → Ω → ℝ} {s t : ℝ} {Y : Ω → State d}
open Increment (Test linear_state linear_noise actual)
open Loom (power)
variable {A C : Slots (Slot d) n} {g : Grid 1}

def mat (k : Fin d) (b l : ℝ) (z : Space d) (r θ : ℝ) (y : Space (D d)) :=
  Recursion.table (update k b l z r θ (drivers k y))

theorem expand_word (k : Fin d) (b l : ℝ) (z : Space d) (r θ : ℝ)
    (y : Space (D d)) (X : State d) (A : Slots (Slot d) n) :
    atWord n (update k b l z r θ (drivers k y) X) A =
      ∑ C, power n (mat k b l z r θ y) A C * atWord n X C := by
  have hx : ∀ i, Linear (fun U => update k b l z r θ (drivers k y) U i) :=
    fun i => (Linear.coord i).plus ((linear_state k b l z r (drivers k y) i).left θ)
  have he := congrFun (Loom.atWord_apply n (mat k b l z r θ y) X) A
  rw [mat,Recursion.eval_table hx] at he
  exact he

theorem field_poly (k : Fin d) (b l : ℝ) (z : Space d) (r : ℝ)
    (X : State d) (i : Slot d) :
    Poly 1 (fun y => Increment.field k b l z r (drivers k y) X i) := by
  have hl := linear_noise k b l z r X i
  have hp (a : Increment.Channel d) : Poly 1 (fun y => drivers k y a) :=
    Poly.sum Finset.univ (F:=fun j y => Increment.row k a j*y j) fun j _ => (Poly.variable j).smul _
  have hh (y : Space (D d)) := hl.expand (drivers k y)
  simp only [hh]
  exact Poly.sum Finset.univ (F:=fun a y => Increment.field k b l z r (basis a) X i*drivers k y a)
    fun a _ => (hp a).smul _

theorem power_poly (k : Fin d) (b l : ℝ) (z : Space d) (r θ : ℝ)
    (A C : Slots (Slot d) n) :
    Poly n (fun y => power n (mat k b l z r θ y) A C) := by
  induction n with
  | zero =>
    simp only [power,Finset.univ_eq_empty,Finset.prod_empty]
    exact Poly.const _ _
  | succ n ih =>
    have hh : Poly 1 (fun y => mat k b l z r θ y (A 0) (C 0)) :=
      (Poly.const 1 (basis (C 0) (A 0))).add ((field_poly k b l z r (basis (C 0)) (A 0)).smul θ)
    have he (y : Space (D d)) : power (n+1) (mat k b l z r θ y) A C =
        mat k b l z r θ y (A 0) (C 0) *
          power n (mat k b l z r θ y) (fun i => A i.succ) (fun i => C i.succ) :=
      Fin.prod_univ_succ (fun i => mat k b l z r θ y (A i) (C i))
    simp only [he]
    simpa only [Nat.add_comm 1 n] using hh.mul (ih (fun i => A i.succ) (fun i => C i.succ))

theorem mat_dilate (k : Fin d) (b l : ℝ) (z : Space d) (r δ : ℝ)
    (y : Space (D d)) :
    mat k b l z r 1 (dilate δ y) = mat k b l z r (Real.sqrt δ) y := by
  have h : drivers k (dilate δ y) = Real.sqrt δ • drivers k y := by
    funext a
    rw [drivers,dilate,dotProduct_smul]
    rfl
  funext i j
  simp only [mat,Recursion.table,h,update,Pi.add_apply,one_smul,Pi.smul_apply,smul_eq_mul]
  exact congrArg (_+·) ((linear_noise k b l z r (basis j) i).scale _ _)

#print axioms expand_word
#print axioms power_poly
#print axioms mat_dilate

end Draw
end
end Landau.Sharp
