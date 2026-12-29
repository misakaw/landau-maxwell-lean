module
public import Sharp.SplitHeat29Boxes
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096

namespace Dual
open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

namespace SplitHeat
namespace Hot
open Turn
variable {d n m : ℕ} {x z M p : Space d} {f g : Scalar d} {i j k : Fin d}
  {ν : Curve d} {μ : Measure (Space d)} {t s a b T r P l c v u : ℝ}

/-- The second square on a hot-cold face controls the
correlation of a scalar martingale with the reverse rotation. -/
def both (k : Fin d) (p : Space d) (c : ℝ) (f : Scalar d) (x : Space d) (i : Fin d) :=
  axialBox k p c f x i + axialBox i p c f x k

theorem two_le (hp : ∀ i, 0 < p i) (c : ℝ) (f : Scalar d) (x : Space d)
    (hi : i ≠ k) : both k p c f x i ≤ face (star k) p c f x i k := by
  let u := fun j => (1/p j)*(rot i k (D j f) x +
    Turn.offset p (Turn.linear (star k) p c f x) i k j)^2
  have hu (j : Fin d) : 0 ≤ u j := mul_nonneg (one_div_pos.mpr (hp j)).le (sq_nonneg _)
  have hh : u i ≤ ∑ j ∈ Finset.univ.erase k, u j :=
    Finset.single_le_sum (f:=u) (fun j _ => hu j) (Finset.mem_erase.mpr
      ⟨hi,Finset.mem_univ _⟩)
  have hk : u k = axialBox k p c f x i := by
    simp [u,axialBox,hi,Turn.offset,Turn.linear,star,off,Ne.symm hi,sub_eq_add_neg]
  have hj : u i = axialBox i p c f x k := by
    simp [u,axialBox,hi,Turn.offset,Turn.linear,star,off,Ne.symm hi,rot_flip i k,
      sub_eq_add_neg]
    ring_nf
    simp
  change _ ≤ ∑ j, u j
  rw [← Finset.add_sum_erase Finset.univ u (Finset.mem_univ k),hk,both,← hj]
  exact add_le_add le_rfl hh

theorem two_le_left (hp : ∀ i, 0 < p i) (c : ℝ) (f : Scalar d) (x : Space d)
    (hi : i ≠ k) : both k p c f x i ≤ face (star k) p c f x k i := by
  refine (two_le hp c f x hi).trans_eq ?_
  rw [decompose hp,decompose hp,add_right_comm]
  congr 2
  apply Finset.sum_congr rfl
  intro j _
  rw [rot_flip i k,neg_sq]

theorem two_le_pair (hp : ∀ i, 0 < p i) (he : Level k p)
    (c : ℝ) (hf : ContDiff ℝ ∞ f) (x : Space d) (i j : Fin d) :
    missing k i j * dirichlet p (rot i j f) x +
      (if j=k then both k p c f x i else 0) +
      (if i=k then both k p c f x j else 0) ≤ face (star k) p c f x i j := by
  by_cases hi : i=k
  · subst i
    by_cases hj : j=k
    · subst j
      simpa [missing,both,axialBox,off,star] using face_nonneg hp (star k) c f x k k
    simpa [missing,star,hj] using two_le_left hp c f x hj
  by_cases hj : j=k
  · subst j
    simpa [missing,star,hi] using two_le hp c f x hi
  simpa only [ite_eq_right hi,ite_eq_right hj,add_zero] using lower hp he c hf x i j

#print axioms two_le_pair

end Hot
end SplitHeat
end Dual
end
end Landau.Sharp
