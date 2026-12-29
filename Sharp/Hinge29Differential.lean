module
public import Sharp.Hinge29Heat
public import Sharp.Hinge29Shift
public import Sharp.Flex29Path
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Hinge
variable {d : ℕ}

open Flex (Mat)
open Rim (Orth orbit)
open Matrix (vecMulVec)
open Roll (blade turn unit)
open scoped Matrix
variable {A B O Q : Mat d} {x u z : Space d} {i j k : Fin d}
    {a b c t h s r α : ℝ}
open Landau.Sharp.Dual Dual.SplitHeat Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open Landau.Velocity.Walk
open March (Grid)
open BeamModel (beta)
open Intrinsic
variable {T ξ l θ δ : ℝ}
open Flex (HasMatDerivAt HasPointDerivAt)
variable {p : ℝ → Coefs} {v : Coefs}
variable {L R : ℝ → Mat d} {m : ℝ → Space d}

def pushed (M D C B : Mat d) := (D*C+M*B)*Mᵀ+(M*C)*Dᵀ

theorem carry_deriv (hl : HasMatDerivAt L A ξ) (hr : HasMatDerivAt R B ξ) :
    HasMatDerivAt (fun s => carry (L s) (R s)) (pushed (L ξ) A (R ξ) B) ξ :=
  Flex.mulEntry_hasDerivAt (fun s => L s * R s) (fun s => (L s)ᵀ)
    (A * R ξ + L ξ * B) Aᵀ ξ (Flex.mulEntry_hasDerivAt _ _ _ _ _ hl hr) (fun i j => hl j i)

theorem fixed_carry_deriv (O : Mat d) (hr : HasMatDerivAt R B ξ) :
    HasMatDerivAt (fun s => carry O (R s)) (carry O B) ξ := by
  have hh := carry_deriv (L:=fun _ => O) (A:=0) (fun i j => hasDerivAt_const _ _) hr
  simpa only [pushed,zero_mul,zero_add,Matrix.transpose_zero,mul_zero,add_zero,carry] using hh

theorem fixed_image_deriv (O : Mat d) (hm : HasPointDerivAt m x ξ) :
    HasPointDerivAt (fun s => O *ᵥ m s) (O *ᵥ x) ξ := by
  have hh := Flex.mulVecPoint_hasDerivAt (fun _ => O) m 0 x ξ
    (fun i j => hasDerivAt_const _ _) hm
  simpa only [Matrix.zero_mulVec,zero_add] using hh

def evolveDot (M D : ℕ → Mat d) (b v : ℕ → Space d) (z : Space d) : ℕ → Space d
  | 0 => 0
  | n+1 => D n *ᵥ evolve M b z n + M n *ᵥ evolveDot M D b v z n + v n

def accumulateDot (M D J H : ℕ → Mat d) : ℕ → Mat d
  | 0 => 0
  | n+1 => pushed (M n) (D n) (accumulate M J n) (accumulateDot M D J H n) + H n

variable {M J : ℝ → ℕ → Mat d} {D H : ℕ → Mat d}
    {b₀ : ℝ → ℕ → Space d} {f : ℕ → Space d} {N : ℕ}

theorem evolve_deriv (hM : ∀ i < N, HasMatDerivAt (fun s => M s i) (D i) ξ)
    (hb : ∀ i < N, HasPointDerivAt (fun s => b₀ s i) (f i) ξ) (z : Space d) :
    HasPointDerivAt (fun s => evolve (M s) (b₀ s) z N)
      (evolveDot (M ξ) D (b₀ ξ) f z N) ξ := by
  induction N with
  | zero => exact fun _ => hasDerivAt_const _ _
  | succ n ih =>
    have hx := ih (fun i hi => hM i (Nat.lt_succ_of_lt hi))
      (fun i hi => hb i (Nat.lt_succ_of_lt hi))
    have hy := Flex.mulVecPoint_hasDerivAt _ _ _ _ _ (hM n (Nat.lt_succ_self n)) hx
    exact fun i => (hy i).add (hb n (Nat.lt_succ_self n) i)

theorem accumulate_deriv (hM : ∀ i < N, HasMatDerivAt (fun s => M s i) (D i) ξ)
    (hJ : ∀ i < N, HasMatDerivAt (fun s => J s i) (H i) ξ) :
    HasMatDerivAt (fun s => accumulate (M s) (J s) N)
      (accumulateDot (M ξ) D (J ξ) H N) ξ := by
  induction N with
  | zero => exact fun _ _ => hasDerivAt_const _ _
  | succ n ih =>
    have hx := ih (fun i hi => hM i (Nat.lt_succ_of_lt hi))
      (fun i hi => hJ i (Nat.lt_succ_of_lt hi))
    have hy := carry_deriv (hM n (Nat.lt_succ_self n)) hx
    exact fun i j => (hy i j).add (hJ n (Nat.lt_succ_self n) i j)

#print axioms fixed_carry_deriv
#print axioms fixed_image_deriv
#print axioms evolve_deriv
#print axioms accumulate_deriv

end Hinge
end
end Landau.Sharp
