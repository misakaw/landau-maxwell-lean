module
public import Sharp.Pearl29Wick
public import Sharp.Seed29Mixture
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

def observe (A : Packet d) (i : Fin A.size) := read (A.Y i) (A.Q i)

def prior (A : Packet d) (J : Fin A.size → Mat d) (f : Space d → ℝ) :=
  ∑ i, A.w i * A.H i * (observe A i).eval (fun y => f (J i *ᵥ y))

def mismatch (A : Packet d) (J : Fin A.size → Mat d) (z f : Space d → ℝ) :=
  ∑ i, A.w i * (observe A i).eval (fun y => (z y-f (J i *ᵥ y))^2)

theorem signed_sum (h : Sway.Proper A.w A.Q) (hz : Poly n z) :
    A.signed z = ∑ i, A.w i * A.H i * (observe A i).eval z :=
  (Seed.mixture_signed (P:=A) (F:=observe A) h (fun i =>
    (show Stage.Ready _ from Or.inr (h.spd i)).wick _) hz).symm

theorem mismatch_bound (h : Vane.Control A k c L B) (J : Fin A.size → Mat d)
    (hz : Poly n z) (hf : Poly m f) :
    (A.signed z-prior A J f)^2 ≤ L*mismatch A J z f := by
  let ψ (i : Fin A.size) (y : Space d) := z y-f (J i *ᵥ y)
  let b (i : Fin A.size) := (observe A i).eval (fun y => (ψ i y)^2)
  have hp (i) : Poly (max n m) (ψ i) :=
    (hz.mono (le_max_left _ _)).sub ((linear (J i) hf).mono (le_max_right _ _))
  have he : A.signed z-prior A J f =
      ∑ i, A.w i*(A.H i*(observe A i).eval (ψ i)) := by
    rw [signed_sum h.proper hz,prior,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show (observe A i).eval (ψ i) = _ from
      Seed.lin_sub (observe A i) hz (linear (J i) hf)]
    ring
  rw [he]
  have hb (i) : 0 ≤ b i := read_nonneg (h.proper.spd i) _ _
  apply le_trans (Sway.square_sum (f:=fun i => A.H i*(observe A i).eval (ψ i))
    h.proper.wt (fun i => sq_nonneg (A.H i)) hb ?_)
  · exact mul_le_mul_of_nonneg_right h.motion (Finset.sum_nonneg fun i _ =>
      mul_nonneg (h.proper.wt i) (hb i))
  intro i
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (read_square (h.proper.spd i) _ (hp i)) (sq_nonneg _)

#print axioms mismatch_bound

end Pearl
end
end Landau.Sharp
