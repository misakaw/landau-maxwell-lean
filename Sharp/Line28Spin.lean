module
public import Sharp.Line28Base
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

namespace Line
open Delta Two
variable {k i j : Fin d} {x c v A Y Z B T : ℝ}

theorem topSpin (hd : 2 ≤ d) (hs : Standard μ) (hk : AxialData μ k)
    (x c h t : ℝ) :
    spinCost μ k t x c h 0 k =
    2*(1-thermalFactor d t)*(c/2+low d t x h-top d t x h)^2 := by
  let v := (1-thermalFactor d t)*(c/2+low d t x h-top d t x h)^2
  have he (j : Fin d) :
      off k j * angle (clockVar μ t j) (meanSq μ t j)
        (α μ k t x h 0 j) (β k x 0 j) (α μ k t x h 0 k) c (star k j k) =
        axis k 0 v j := by
    by_cases hj : j = k
    · subst j
      simp [axis,off]
    rw [hk.var hs,hk.means hs,project hd hs hk]
    simp [off,star,hj,Ne.symm hj,axis,angle,v]
  rw [spinCost]
  simp only [he,axis_sum,zero_add]
  rw [mul_assoc (2:ℝ) (1-thermalFactor d t)]
  change 2*(1/order d)*(order d*v) = 2*v
  have hq := order_pos hd
  field_simp

theorem lowSpin (hd : 2 ≤ d) (hs : Standard μ) (hk : AxialData μ k)
    (hi : i ≠ k) (x c h t : ℝ) :
    spinCost μ k t x c h 0 i =
    2/order d*(cap d t*(c/2+top d t x h-low d t x h)^2 +
      base d t*(c/2-2*x-low d t x h)^2) := by
  rw [spinCost,Finset.sum_eq_single k]
  · rw [hk.var hs,hk.means hs,project hd hs hk]
    simp [axis,star,off,hi,hi.symm,β,angle,cap,base]
    ring
  · intro j _ hj
    rw [hk.var hs,hk.means hs,project hd hs hk]
    simp [axis,star,hj,hi,angle]
  simp

theorem noGap (hd : 2 ≤ d) (hs : Standard μ) (hk : AxialData μ k) (ht : 0 < t)
    (i : Fin d) (x c h : ℝ) : missingCost μ k t x c h 0 i = 0 := by
  unfold missingCost
  suffices (∑ j, Turn.missing k i j *
      (Delta.load μ k t x h 0 i-α μ k t x h 0 i*clockTemp μ t j)) = 0 by
    rw [this,mul_zero]
  apply Finset.sum_eq_zero
  intro j _
  by_cases hm : Turn.missing k i j = 0
  · rw [hm,zero_mul]
  obtain ⟨hi,hj,_⟩ := Turn.indices hm
  rw [load_as hd hs ht,hk.var hs,hk.means hs,hk.temps hs]
  simp [axis,hi,hj]

#print axioms topSpin
#print axioms lowSpin
#print axioms noGap

end Line

end Dual

end
end Landau.Sharp
