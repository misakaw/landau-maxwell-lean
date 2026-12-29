module
public import Sharp.Stage29Gaussian
public import Sharp.Vane29Sequence
public import Sharp.Sway29Travel
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Pearl
variable {d : ℕ}

open Landau.Velocity.LocalLimit Landau.Velocity.Atom Landau.Angular Landau.Sharp.Dual
open Glide
variable {k : Fin d} {n : ℕ} {g f z p q w : Space d → ℝ}
  {F P : ℕ → Space d → ℝ} {R : ℕ → Packet d} {μ : Measure (Space d)}
  {a b t u c r s L M K B : ℝ}
open Flex (Mat)
open Stage (read)
open scoped Matrix
variable {m : ℕ} {A : Packet d} {Q : Mat d} {x : Space d}

theorem linear (A : Mat d) (hf : Poly n f) : Poly n (fun y => f (A *ᵥ y)) := by
  have hx (j : Fin d) : Poly 1 (fun y => (A *ᵥ y) j) :=
    Poly.sum (F:=fun i y => A j i * y i) Finset.univ fun i _ => (Poly.variable i).smul _
  induction hf with
  | const n a => exact Poly.const n a
  | add _ _ ha hb => exact ha.add hb
  | smul a _ ha => exact ha.smul a
  | step _ ha => exact ha.step
  | @coord j n f _ ha =>
    simpa only [Nat.add_comm 1 n] using (hx j).mul ha

theorem read_nonneg (hp : Q.PosDef) (x : Space d) (f : Space d → ℝ) :
    0 ≤ (read x Q).eval (fun y => (f y)^2) := by
  unfold Stage.read
  rw [dite_eq_left hp]
  exact integral_nonneg fun _ => mul_nonneg (Flex.normal_pos hp _ _).le (sq_nonneg _)

theorem read_square (hp : Q.PosDef) (x : Space d) (hf : Poly n f) :
    ((read x Q).eval f)^2 ≤ (read x Q).eval (fun y => (f y)^2) := by
  let U := read x Q
  let a := U.eval f
  have hw := (show Stage.Ready Q from Or.inr hp).wick x
  have ht := read_nonneg hp x (fun y => f y-a)
  have he : (fun y => (f y-a)^2) = fun y => (f y)^2-2*a*f y+a^2 := funext fun y => by ring
  rw [he,Seed.lin_add U (((hf.pow 2).mono (le_max_left _ n)).sub
      ((hf.smul (2*a)).mono (le_max_right _ n))) (Poly.const 0 (a^2)),
    Seed.lin_sub U (hf.pow 2) (hf.smul (2*a)),U.mul hf,show U.eval (fun _ => a^2) = a^2
      from hw.const _] at ht
  change a^2 ≤ U.eval _
  change 0 ≤ U.eval (fun y => f y^2)-2*a*a+a^2 at ht
  linarith only [ht]

#print axioms linear
#print axioms read_square

end Pearl
end
end Landau.Sharp
