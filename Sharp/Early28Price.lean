module
public import Sharp.Early28Weights
public import Sharp.Early28Spin
public import Sharp.Early28Chord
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

namespace Early
open Delta
variable {μ₀ : Measure (Space 3)} {k i j : Fin 3} {T : ℝ}

def excess (μ₀ : Measure (Space 3)) (t : ℝ) (i : Fin 3) :=
  info μ₀ t i - 1/clockVar μ₀ t i

def item (μ₀ : Measure (Space 3)) (k : Fin 3) (t : ℝ) (i : Fin 3) :=
  let δ := diffusivity μ₀ k
  let p := weights k δ t i
  let v := shift k δ t i
  amp μ₀ k t i - δ*t/clockVar μ₀ t i + p*poly k t t i/2 +
    (1/p-2*δ*t)/2 * excess μ₀ t i + v/2 * info μ₀ t i

def left (μ₀ : Measure (Space 3)) (k : Fin 3) (t : ℝ) :=
  let δ := diffusivity μ₀ k
  Delta.price μ₀ k t (Axial.timeX t) (δ*t) (1/2) (weights k δ t) (poly k t t)
    (shift k δ t) (info μ₀ t) + flat δ t * t

def targetCap (t : ℝ) :=
  (order 3+2)*Axial.timeX t*Axial.u (Axial.timeX t)/Axial.s (Axial.timeX t)

theorem left_eq (μ₀ : Measure (Space 3)) (k : Fin 3) (t : ℝ) :
    left μ₀ k t/2 = (∑ i, item μ₀ k t i)+flat (diffusivity μ₀ k) t*t/2 := by
  rw [left,add_div,Delta.price,Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [item,amp,α,excess]
  ring

theorem item_hot (μ₀ : Measure (Space 3)) (k : Fin 3) (t : ℝ) :
    item μ₀ k t k =
      amp μ₀ k t k - diffusivity μ₀ k*t/clockVar μ₀ t k +
      pH (diffusivity μ₀ k) t * hot t t/2 + 5/2*t^3*excess μ₀ t k +
      1/2000*diffusivity μ₀ k*scale t*info μ₀ t k := by
  simp only [item,weights,shift,poly,axis,ite_true,reciprocalH]
  ring

theorem item_cold (hn : Standard μ₀) (ht : 0 < t) (hi : i ≠ k) :
    item μ₀ k t i ≤
      amp μ₀ k t i + pC (diffusivity μ₀ k) t*cold t t/2 + 2*t^2*excess μ₀ t i := by
  have ha := div_nonneg (mul_nonneg (hn.diffusivity_nonneg h3 k) ht.le)
    (clockVar_pos h3 hn ht i).le
  simp only [item,weights,shift,poly,axis,ite_eq_right hi,reciprocalC]
  linarith only [ha]

def ordinary (μ₀ : Measure (Space 3)) (k i j : Fin 3) (t : ℝ) :=
  ((amp μ₀ k t k-1)/t + (amp μ₀ k t i-1/2)/t + (amp μ₀ k t j-1/2)/t -
    (targetCap t-2)/t) + (1/4+237/200) +
    5/2*(t^2 * excess μ₀ t k) + 2*(t * excess μ₀ t i + t * excess μ₀ t j)

def singular (μ₀ : Measure (Space 3)) (k : Fin 3) (t : ℝ) :=
  21/320 - t^2/clockVar μ₀ t k + 1/2000*(scale t/t)*(t^2*info μ₀ t k)

theorem price_compare (hn : Standard μ₀) (ht : 0 < t)
    (hi : i ≠ k) (hj : j ≠ k) (he : i ≠ j) :
    left μ₀ k t / 2 - targetCap t ≤
      ordinary μ₀ k i j t*t + singular μ₀ k t * (diffusivity μ₀ k/t) := by
  have hw := weight_budget (hn.diffusivity_nonneg h3 k) ht
  rw [left_eq,triple hi hj he,item_hot]
  have hv := clockVar_pos h3 hn ht k
  have hs : singular μ₀ k t * (diffusivity μ₀ k/t) =
      21/320 * (diffusivity μ₀ k/t) - diffusivity μ₀ k*t/clockVar μ₀ t k +
        1/2000*diffusivity μ₀ k*scale t*info μ₀ t k := by
    unfold singular
    field_simp
  rw [hs]
  simp only [ordinary,add_mul,sub_mul,div_mul_cancel₀ _ ht.ne']
  linarith only [hw,item_cold hn ht hi,item_cold hn ht hj]

#print axioms price_compare

end Early

end Dual

end
end Landau.Sharp
