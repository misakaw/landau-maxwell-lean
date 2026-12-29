module
public import Sharp.March29Step
public import Mathlib.Tactic.Positivity
@[expose] public section
namespace Landau.Sharp
open Set Filter Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace March
variable {d : ℕ}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F G : ℝ → E} {T a b ε δ : ℝ}
variable {x z u v : E} {h c t : ℝ}

theorem stability (A : E →L[ℝ] E) (ha : ‖A‖ ≤ c)
    (hh : 0 ≤ h)
    (hu : ‖u-x-h • A x‖ ≤ ε*h) (hv : ‖v-z-h • A z‖ ≤ ε*h) :
    ‖u-v‖ ≤ (1+c*h)*‖x-z‖+2*ε*h := by
  have hm : ‖h • A (x-z)‖ ≤ h*(c*‖x-z‖) := by
    rw [norm_smul,Real.norm_of_nonneg hh]
    exact mul_le_mul_of_nonneg_left
      ((A.le_opNorm _).trans (mul_le_mul_of_nonneg_right ha (norm_nonneg _))) hh
  calc
    _ = ‖(x-z+h • A (x-z)) + ((u-x-h • A x)-(v-z-h • A z))‖ := by
      rw [map_sub,smul_sub]
      congr 1
      abel
    _ ≤ ‖x-z‖+h*(c*‖x-z‖)+(ε*h+ε*h) :=
      (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
        (add_le_add le_rfl hm)) ((norm_sub_le _ _).trans (add_le_add hu hv)))
    _ = _ := by ring

theorem growth (hc : 0 ≤ c) (he : 0 ≤ ε) (ht : 0 ≤ t) (hh : 0 ≤ h) :
    (1+c*h)*(ε*t*Real.exp (c*t))+ε*h ≤ ε*(t+h)*Real.exp (c*(t+h)) := by
  have h₁ := mul_le_mul_of_nonneg_right
    (show 1+c*h ≤ Real.exp (c*h) by simpa only [add_comm] using Real.add_one_le_exp (c*h))
    (show 0 ≤ ε*t*Real.exp (c*t) by positivity)
  have h₂ := mul_le_mul_of_nonneg_left
    (Real.one_le_exp_iff.mpr (show 0 ≤ c*(t+h) by positivity))
    (mul_nonneg he hh)
  calc
    _ ≤ Real.exp (c*h)*(ε*t*Real.exp (c*t))+ε*h*Real.exp (c*(t+h)) :=
      add_le_add h₁ (by simpa using h₂)
    _ = _ := by rw [mul_add c,Real.exp_add]; ring

/-- Arbitrary nondecreasing time grid. Zero increments are allowed. -/
structure Grid (T : ℝ) where
  size : ℕ
  time : ℕ → ℝ
  first : time 0 = 0
  last : time size = T
  asc : ∀ i, i < size → time i ≤ time (i+1)

namespace Grid

def dt (r : Grid T) (i : ℕ) := r.time (i+1)-r.time i

theorem le_time (r : Grid T) {i k : ℕ} (hik : i ≤ k) (hk : k ≤ r.size) :
    r.time i ≤ r.time k := by
  induction k, hik using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih => exact (ih (Nat.le_of_succ_le hk)).trans (r.asc _ hk)

theorem mem (r : Grid T) {i : ℕ} (hi : i ≤ r.size) : r.time i ∈ Icc 0 T := by
  constructor
  · simpa only [r.first] using r.le_time (Nat.zero_le i) hi
  simpa only [r.last] using r.le_time hi le_rfl

theorem nonneg (r : Grid T) {i : ℕ} (hi : i < r.size) : 0 ≤ r.dt i :=
  sub_nonneg.mpr (r.asc i hi)

theorem shift (r : Grid T) (i : ℕ) : r.time i+r.dt i = r.time (i+1) :=
  by unfold dt; ring

def Accurate (r : Grid T) (A : ℝ → E →L[ℝ] E) (X : ℕ → E) (ε : ℝ) : Prop :=
  ∀ i, i < r.size →
    ‖X (i+1)-X i-r.dt i • A (r.time i) (X i)‖ ≤ ε*r.dt i

end Grid

#print axioms stability
#print axioms growth

end March
end
end Landau.Sharp
