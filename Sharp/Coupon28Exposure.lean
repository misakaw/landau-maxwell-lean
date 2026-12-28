module
public import Sharp.Coupon28Mass
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Dual

open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

variable {n m l : ℕ} {f g : Space d → ℝ} {i j : Fin d}

namespace Turn

variable {k : Fin d} {p : Space d} {T B Q : ℝ}

theorem incidence (k : Fin d) (v : Space d) :
    (∑ i, ∑ j, missing k i j * v i) = (order d-1)*others v k := by
  have hh (i : Fin d) : (∑ j, missing k i j * v i) = (order d-1)*(off k i*v i) := by
    rw [← Finset.sum_mul]
    simp only [missing,Finset.sum_sub_distrib,off_count,star_count]
    unfold off axis
    by_cases hi : i=k
    · subst i; simp
    rw [ite_eq_right hi,ite_eq_right (Ne.symm hi),one_mul]
  simp only [hh,← Finset.mul_sum,off_sum]

theorem both_incidence (k : Fin d) (v : Space d) (B : ℝ) :
    (∑ i, ∑ j, missing k i j * (B * (v i + v j))) =
        2*B*(order d-1)*others v k := by
  have he (i j : Fin d) : missing k i j * (B * (v i + v j)) =
      B*(missing k i j*v i) + B*(missing k j i*v j) := by rw [missing_symm k j i];ring
  simp only [he,Finset.sum_add_distrib,← Finset.mul_sum]
  rw [Finset.sum_comm (f:=fun i j => missing k j i * v j),incidence]
  ring

theorem exposure (hd : 2 ≤ d) (hs : Standard μ)
    (hk : ∀ i, Velocity.diagonal μ i ≤ Velocity.diagonal μ k)
    (hp : ∀ i, 0 < p i) (hB : ∀ i, i ≠ k → evolve p T 0 i = B)
    (hQ : ∀ i, i ≠ k → p i = Q) (ht : 0 ≤ t) :
    adjustment μ k p T t ≤
      (Axial.r (Axial.timeX t))^2/2*(order d-1)*diffusivity μ k*
        (B+t*(4*(Q+avg p)*diffusivity μ k/(d:ℝ))) := by
  have hq := order_pos hd
  let W := B+t*(4*(Q+avg p)*diffusivity μ k/(d:ℝ))
  let c := Axial.r (Axial.timeX t)
  have hv (i j : Fin d) :
      missing k i j * ((c/2)^2 * provision μ p T (Velocity.diagonal μ) i j t) ≤
      missing k i j * (((c/2)^2 * W) * (Velocity.diagonal μ i + Velocity.diagonal μ j)) := by
    by_cases hm : missing k i j = 0
    · simp [hm]
    obtain ⟨hi,hj,_⟩ := indices hm
    rw [mul_assoc ((c/2)^2) W]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
      (missing_nonneg _ _ _)
    have ha := supplement_small hd hs hk hp hi hj
    rw [hQ j hj] at ha
    rw [provision,hB i hi,hB j hj]
    unfold W
    linear_combination mul_le_mul_of_nonneg_left ha ht
  apply le_trans (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
      Finset.sum_le_sum (s:=Finset.univ) fun j _ => hv i j) (one_div_pos.mpr hq).le)
  have hs' : others (Velocity.diagonal μ) k = order d*diffusivity μ k := by
    rw [others,hs.trace,diffusivity]
    field_simp
  rw [both_incidence,hs']
  apply le_of_eq
  unfold W c
  field_simp

#print axioms exposure

end Turn

end Dual

end
end Landau.Sharp
