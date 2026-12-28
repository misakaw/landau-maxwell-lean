module
public import Sharp.SpeedBudget
public import Sharp.SpeedExpand
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}


namespace Speed

variable {g x : ℝ} {J : Fin d → ℝ}

theorem offset_mul (hd : 2 ≤ d) (μ : Measure (Space d)) (i : Fin d) :
    Chord.offset μ i = -(diagonal μ i-1)/order d := by
  have := order_pos hd
  unfold Chord.offset diffusivity
  field_simp
  unfold order
  ring

theorem center_sum (hd : 2 ≤ d) (hs : Standard μ)
    {A B E : ℝ} {p : Fin d → ℝ}
    (hJ : ∀ j, J j = A+Chord.offset μ j*B+E*(2*t*(p j)^2)) :
    (∑ j, J j) = (d:ℝ)*A + E*(2*t*∑ j, (p j)^2) := by
  simp_rw [hJ]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,← Finset.sum_mul,Chord.offset_zero hd hs,zero_mul,add_zero,
    ← Finset.mul_sum,← Finset.mul_sum]

theorem raw_repr (hd : 2 ≤ d) (hs : Standard μ) (ht : 0 < t) (hx : 0 ≤ x)
    (i : Fin d)
    (hJ : ∀ j, J j = 2*Real.exp (2*g*t*(x-1))*
      (((1/(2*Real.sqrt t)+g*(x-1)*Real.sqrt t)*Real.sqrt (prescribed μ (t*x) j)+
        Real.sqrt t*clockRootD μ j t x)^2 +
        (x-1)*prescribed μ (t*x) j/(2*order d))) :
    clockEnergy μ t x / d +
      Real.exp (-2*g*t)*(g^2-1/(2*order d*t))*(diagonal μ i-1) +
        (J i - (∑ j, J j)/(d:ℝ)) = raw μ i g t x := by
  have hj := fun j => (hJ j).trans (decompose hd hs ht hx j g)
  have h₀ := center_sum (t := t) (p := fun j => clockRootD μ j t x) hd hs hj
  have h : 0 < (d:ℝ) := by exact_mod_cast (by omega : 0 < d)
  rw [h₀,hj i,offset_mul hd]
  unfold raw regular remainder clockEnergy
  generalize Real.exp (2*g*t*(x-1)) = u
  generalize Real.exp (-2*g*t) = v
  generalize Real.exp (2*t*(x-1)) = w
  generalize skew (order d) g (relaxationRate d) t x = C
  generalize scalarJ (order d) g t x = D
  have := order_pos hd
  field_simp
  ring

#print axioms raw_repr

end Speed

end
end Landau.Sharp
