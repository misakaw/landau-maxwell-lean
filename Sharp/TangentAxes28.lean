module
public import Sharp.TangentModel28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Tangent

open ProbabilityTheory Landau.Velocity.Atom
open scoped NNReal

variable {q : ℕ} {j : Fin (q+1)} {v x : Space (q+1)} {c θ : ℝ}


def dot (u y : Axis d → ℝ) := ∑ a, u a * y a

def cart (i : Fin d) (a : Axis d) := if Sum.inl i = a then (1:ℝ) else 0

def angular (j i : Fin d) : Axis d → ℝ
  | .inl _ => 0
  | .inr p => (if (j,i) = p.val then 1 else 0) - (if (i,j) = p.val then 1 else 0)

theorem dot_comm (u y : Axis d → ℝ) : dot u y = dot y u := by
  simp only [dot,mul_comm]

theorem dot_cart (i : Fin d) (y : Axis d → ℝ) : dot (cart i) y = y (.inl i) := by
  simp [dot,cart]

theorem angular_rev (i k : Fin d) : angular i k = -angular k i := by
  funext a
  cases a <;> simp [angular]

theorem dot_angular_lt (y : Axis d → ℝ) {i k : Fin d} (h : i < k) :
    dot (angular i k) y = y (.inr ⟨(i,k),h⟩) := by
  simp only [dot,Fintype.sum_sum_type,angular,zero_mul,Finset.sum_const_zero,zero_add]
  rw [Finset.sum_eq_single (⟨(i,k),h⟩ : Edge d)]
  · simp [h.ne]
  · intro p _ hp
    have hh : (i,k) ≠ p.val := fun e => hp (Subtype.ext e.symm)
    have h' : (k,i) ≠ p.val := by
      intro he
      have hl := p.property
      rw [← he] at hl
      exact h.asymm hl
    simp [hh,h']
  · simp

theorem dot_angular_gt (y : Axis d → ℝ) {i k : Fin d} (h : k < i) :
    dot (angular i k) y = -y (.inr ⟨(k,i),h⟩) := by
  rw [angular_rev,← dot_angular_lt y h]
  simp [dot]

theorem dot_angular (j : Fin d) {i : Fin d} (hi : i ≠ j) (k : Fin d) :
    dot (angular j i) (angular j k) = if k = i then 1 else 0 := by
  rcases lt_or_gt_of_ne hi with h|h
  · rw [dot_angular_gt _ h]
    simp [angular,hi.symm]
  · rw [dot_angular_lt _ h]
    simp [angular,hi.symm]

theorem dot_cart_cart (i k : Fin d) :
    dot (cart i) (cart k) = if k = i then 1 else 0 := by simp [dot_cart, cart]

theorem dot_cart_angular (i k l : Fin d) :
    dot (cart i) (angular k l) = 0 := by rw [dot_cart]; rfl

theorem dot_angular_cart (i k l : Fin d) :
    dot (angular i k) (cart l) = 0 := by rw [dot_comm,dot_cart_angular]

def plane (j i : Fin d) (u w : ℝ) : Axis d → ℝ :=
  u • cart i + w • angular j i

theorem dot_plane (j i : Fin d) (u w : ℝ) (y : Axis d → ℝ) :
    dot (plane j i u w) y = u * y (.inl i) + w * dot (angular j i) y := by
  rw [← dot_cart i y]
  simp only [plane,dot,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,
    Finset.sum_add_distrib,Finset.mul_sum,mul_assoc]

theorem dot_plane_plane (j : Fin d) {i : Fin d} (hi : i ≠ j)
    (k : Fin d) (u w z p : ℝ) :
    dot (plane j i u w) (plane j k z p) = if i = k then u*z+w*p else 0 := by
  rw [dot_comm,dot_plane,← dot_cart k (plane j i u w),dot_comm (cart _),dot_plane,dot_angular_cart,dot_comm (angular j k),
    dot_plane,dot_angular j hi]
  by_cases h : i = k
  · simp [h,cart,angular]; ring
  simp [cart,angular,h,Ne.symm h]

end Tangent

end
end Landau.Sharp
