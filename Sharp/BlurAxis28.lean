module
public import Sharp.BlurSplit28
public import Sharp.MovingFrame28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Blur

open Landau.Dynamics Landau.Velocity.Atom

variable {x y z : Space d} {α β q δ : ℝ}


theorem frame_diag (j i : Fin d) :
    diagonal (Moving.frame j) i = if i = j then (d:ℝ) else 0 := by
  rw [Landau.Velocity.diagonal,rawMoment,Moving.frame,Beams.integral_pair]
  by_cases h : i = j
  · subst i
    simp only [Pi.neg_apply,neg_mul_neg,Beams.tip,Pi.smul_apply,smul_eq_mul,e,ite_true,mul_one,
      Real.mul_self_sqrt (Nat.cast_nonneg _)]
    ring
  simp [Beams.tip,e,h,Ne.symm h]

theorem frame_interpolation (hd : 2 ≤ d) (j : Fin d) (hδ : δ = diffusivity μ j)
    (hside : ∀ i, i ≠ j → diagonal μ i = δ) (hc : a^2 = 1-δ) (i : Fin d) :
    diagonal μ i = δ + a^2 * diagonal (Moving.frame j) i := by
  rw [frame_diag,hc]
  by_cases hij : i = j
  · subst i
    rw [ite_eq_left rfl,hδ,diffusivity]
    have ho := order_pos hd
    field_simp
    rw [order]
    ring
  simp [hij,hside i hij]

theorem plane_side {μ : Measure (Space 2)} (hs : Standard μ) (j : Fin 2)
    (i : Fin 2) (hi : i ≠ j) : diagonal μ i = diffusivity μ j := by
  have h := hs.trace
  rw [Fin.sum_univ_two] at h
  norm_num at h
  rw [diffusivity,order]
  norm_num
  fin_cases i <;> fin_cases j <;> simp_all <;> linarith

variable [NeZero d]

theorem axis_split (hd : 2 ≤ d) (hs : Standard μ) (j : Fin d)
    (he : δ = diffusivity μ j) (hside : ∀ i, i ≠ j → diagonal μ i = δ)
    (hδ : 0 < δ) (ha : 0 ≤ a) (hc : a^2 = 1-δ)
    (x : Space d) (ht : 0 < t) :
    tagLaw μ (a • x) 1 t =
      law (logMix (tagLaw (Moving.frame j) x 1 t) a (δ * scale t)) :=
  split hd (Beams.standard j) hs hδ ha hc (frame_interpolation hd j he hside hc)
    x zero_lt_one ht

theorem plane_split {μ : Measure (Space 2)} (hs : Standard μ) (j : Fin 2)
    (he : δ = diffusivity μ j) (hδ : 0 < δ) (ha : 0 < a) (hc : a^2 = 1-δ)
    (x : Space 2) (ht : 0 < t) :
    tagLaw μ x 1 t =
      law (logMix (tagLaw (Moving.frame j) (a⁻¹ • x) 1 t) a (δ * scale t)) := by
  have hside (i) (hi : i ≠ j) : diagonal μ i = δ := (plane_side hs j i hi).trans he.symm
  simpa only [smul_inv_smul₀ ha.ne'] using
    axis_split le_rfl hs j he hside hδ ha.le hc (a⁻¹ • x) ht

#print axioms plane_split

end Blur

end
end Landau.Sharp
