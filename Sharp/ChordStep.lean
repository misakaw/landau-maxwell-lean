module
public import Landau.WalkLaw
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}


namespace Chord

/- We first condition on the channel names and the angular signs.
A Cartesian sign is left free even after this conditioning. -/

def pairV (p x : Space d) := ∑ i, p i*x i

theorem pair_add (p x y : Space d) : pairV p (x+y) = pairV p x + pairV p y := by
  simp only [pairV,Pi.add_apply,mul_add,Finset.sum_add_distrib]

theorem pair_sub (p x y : Space d) : pairV p (x-y) = pairV p x - pairV p y := by
  simp only [pairV,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]

theorem pair_smul (p x : Space d) (a : ℝ) : pairV p (a • x) = a*pairV p x := by
  simp only [pairV,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_left_comm a]

theorem pair_comm (p x : Space d) : pairV p x = pairV x p :=
  Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem pair_basis (p : Space d) (i : Fin d) : pairV p (e i) = p i := by
  simp [pairV,e]

theorem pair_spin (p x : Space d) (i j : Fin d) :
    pairV p (spinVec i j x) = x i*p j - x j*p i := by
  rw [spinVec,pair_sub,pair_smul,pair_smul,pair_basis,pair_basis]

theorem square_add (x v : Space d) :
    r2 (x+v) = r2 x + 2*pairV x v + r2 v := by
  simp only [r2,pairV,Pi.add_apply,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

def spinCoeff (d : ℕ) (h : ℝ) (b : Bool) : ℝ :=
  (if b then 1 else -1) * Real.sqrt h * Real.sqrt (count d / order d)

def turn (h : ℝ) (a : Event d) (x : Space d) : Space d :=
  match a.1 with
  | .inl _ => (1-2*h) • x
  | .inr (i,j) => (1-2*h) • x + spinCoeff d h a.2 • spinVec i j x

def dual (h : ℝ) (a : Event d) := turn h (a.1,!a.2)

def shift (M : Space d) (h : ℝ) (a : Event d) : Space d :=
  match a.1 with
  | .inl i => Real.sqrt h • (Real.sqrt (2*count d)*Real.sqrt (M i)) • e i
  | .inr _ => 0

theorem turn_add (h : ℝ) (a : Event d) (x y : Space d) :
    turn h a (x+y) = turn h a x + turn h a y := by
  rcases a with ⟨i|⟨i,j⟩,b⟩
  · exact smul_add _ _ _
  ext k
  simp only [turn,spinVec,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.sub_apply]
  ring

theorem turn_smul (h : ℝ) (a : Event d) (x : Space d) (c : ℝ) :
    turn h a (c • x) = c • turn h a x := by
  rcases a with ⟨i|⟨i,j⟩,b⟩ <;> ext k <;>
    simp only [turn,spinVec,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.sub_apply] <;> ring

theorem duality (h : ℝ) (a : Event d) (p x : Space d) :
    pairV p (turn h a x) = pairV (dual h a p) x := by
  rw [pair_comm (dual h a p)]
  rcases a with ⟨i|⟨i,j⟩,b⟩
  · simp only [turn,dual,pair_smul,pair_comm x p]
  simp only [dual,turn,pair_add,pair_smul,pair_spin,pair_comm x p]
  cases b <;> simp [spinCoeff] <;> ring

theorem spinCoeff_square (hd : 2 ≤ d) (hh : 0 ≤ h) (b : Bool) :
    spinCoeff d h b ^ 2 = h*(count d/order d) := by
  have := count_nonneg d
  have := order_pos hd
  cases b <;> simp [spinCoeff,mul_pow,Real.sq_sqrt hh,
    Real.sq_sqrt (show 0 ≤ count d/order d by positivity)]

theorem turn_spin_square (hd : 2 ≤ d) (hh : 0 ≤ h) (i j : Fin d) (b : Bool)
    (x : Space d) :
    r2 (turn h (.inr (i,j),b) x) = (1-2*h)^2*r2 x +
      h*(count d/order d)*r2 (spinVec i j x) := by
  simp only [turn,square_add,r2_smul,spinCoeff_square hd hh,pair_smul]
  rw [pair_comm, pair_smul, pair_comm,pair_spin]
  ring

#print axioms duality
#print axioms turn_spin_square

end Chord

end
end Landau.Sharp
