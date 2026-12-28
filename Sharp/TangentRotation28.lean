module
public import Sharp.TangentAxes28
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


def cosMix (q : ℕ) (a : ℝ) := Real.sqrt (base q) / Real.sqrt (width q a)
def sinMix (q : ℕ) (a : ℝ) := a / Real.sqrt q / Real.sqrt (width q a)

theorem mixed_norm (hq : 0 < q) (a : ℝ) :
    cosMix q a ^ 2 + sinMix q a ^ 2 = 1 := by
  unfold cosMix sinMix
  simp only [div_pow,Real.sq_sqrt (base_pos hq).le,Real.sq_sqrt (width_pos hq a).le,
    Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [← add_div]
  exact div_self (width_pos hq a).ne'

abbrev Index (q : ℕ) := Fin q ⊕ Option (Fin q)

/-- The first block drives the transverse process. The complementary
block gives the independent innovations of the sheared axial process. -/
def rotate (j : Fin (q+1)) (a : ℝ) : Index q → Axis (q+1) → ℝ
  | .inl i => plane j (j.succAbove i) (cosMix q a) (sinMix q a)
  | .inr (.some i) => plane j (j.succAbove i) (sinMix q a) (-cosMix q a)
  | .inr .none => cart j

theorem dot_cart_plane (j : Fin (q+1)) (i : Fin q) (p r : ℝ) :
    dot (cart j) (plane j (j.succAbove i) p r) = 0 := by
  rw [dot_cart]
  simp [plane,cart,angular,Fin.succAbove_ne j i]

theorem dot_plane_cart (j : Fin (q+1)) (i : Fin q) (p r : ℝ) :
    dot (plane j (j.succAbove i) p r) (cart j) = 0 := by
  rw [dot_comm,dot_cart_plane]

theorem rotate_orthogonal (j : Fin (q+1)) (a : ℝ) (i k : Index q) (hi : i ≠ k) :
    ∑ b, rotate j a i b * rotate j a k b = 0 := by
  change dot (rotate j a i) (rotate j a k) = 0
  rcases i with i|(_|i) <;> rcases k with k|(_|k) <;>
    simp only [rotate,dot_cart_plane,dot_plane_cart,dot_plane_plane _ (Fin.succAbove_ne _ _),
      Fin.succAbove_inj] <;>
    first | contradiction | (split <;> first | rfl | ring1 | (exfalso; apply hi; simp_all))

theorem rotate_unit (hq : 0 < q) (j : Fin (q+1)) (a : ℝ) (i : Index q) :
    ∑ b, rotate j a i b ^ 2 = 1 := by
  simp only [sq]
  change dot (rotate j a i) (rotate j a i) = 1
  rcases i with i|(_|i)
  · rw [rotate,dot_plane_plane _ (Fin.succAbove_ne _ _),ite_eq_left rfl]
    simpa only [sq] using mixed_norm hq a
  · simp only [rotate,dot_cart_cart,ite_true]
  · rw [rotate,dot_plane_plane _ (Fin.succAbove_ne _ _),ite_eq_left rfl]
    linarith only [mixed_norm hq a]

end Tangent

end
end Landau.Sharp
