module
public import Sharp.Vicinity28Cert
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

namespace Vicinity

theorem strict_price (μ : Measure (Space d)) (t r : ℝ) (P I w : Space d)
    (hp : ∀ i, 0 < P i) (hw : ∀ i, 0 < w i) (hs : ∑ i, w i = 1)
    {m : ℝ} (hm : 0 < m)
    (hb : (∑ i, (I i - 1/clockVar μ t i)*P i/w i) < m^2) :
    price μ t r (fun i => w i*m/P i) P I < 2*((∑ i, coef μ t r i) + m) := by
  have he (i : Fin d) :
      2*coef μ t r i + (w i*m/P i*P i + 1/(w i*m/P i)*(I i-1/clockVar μ t i)) =
      2*coef μ t r i + (w i*m + ((I i-1/clockVar μ t i)*P i/w i)/m) := by
    have ha := hp i
    have hc := hw i
    field_simp
  unfold price
  simp only [he,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,
    ← Finset.sum_div,hs,one_mul]
  have hg := (div_lt_iff₀ hm).mpr (by rw [← sq]; exact hb :
    (∑ i, (I i - 1/clockVar μ t i)*P i/w i) < m*m)
  linarith only [hg]

variable {k : Fin d}

theorem strict_row (hd : 2 ≤ d) (hs : Standard μ) (h : AxialData μ k)
    {P Q a p g : ℝ} (hp : 0 < P) (hq : 0 < Q) (ha : 0 < a) (ha' : a < 1)
    (hb : Axial.Row (order d) (thermalFactor d t) (retained d t) (Axial.timeX t) P Q p g a) :
    ∃ v : Space d, (∀ i, 0 < v i) ∧ Turn.Level k v ∧
      invoice μ t v (axis k P Q) < ceiling d t := by
  have ho := order_pos hd
  have hP (i : Fin d) : 0 < axis k P Q i := by
    unfold axis
    split
    · exact hp
    exact hq
  have hw (i : Fin d) : 0 < axis k a ((1-a)/order d) i := by
    unfold axis
    split
    · exact ha
    exact div_pos (sub_pos.mpr ha') ho
  have hw' : (∑ i, axis k a ((1-a)/order d) i) = 1 := by
    rw [axis_sum]
    field_simp
    ring
  have hv := strict_price μ t (Axial.timeX t) (axis k P Q)
    (chordInfo μ 0 ((d:ℝ)/order d) t) _ hP hw hw' hb.margin
    ((h.weight_error hd hs t P Q a).le.trans_lt hb.square)
  refine ⟨(fun i => axis k a ((1-a)/order d) i * Axial.L (order d) (thermalFactor d t)
    (Axial.timeX t) / axis k P Q i),(fun i => div_pos (mul_pos (hw i) hb.margin) (hP i)),?_,?_⟩
  · intro i j hi hj
    simp only [axis,ite_eq_right hi,ite_eq_right hj]
  rw [h.alpha hd hs,axis_sum] at hv
  unfold Axial.L at hv ⊢
  unfold invoice ceiling
  linarith only [hv]

#print axioms strict_row

end Vicinity

end Dual

end
end Landau.Sharp
