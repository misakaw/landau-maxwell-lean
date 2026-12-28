module
public import Sharp.Arc28Envelope
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Arc

open Landau.Dynamics Landau.Velocity.Atom

variable {p q x y l u v z c : ℝ}


open AngleMix

namespace Slide

variable {n : ℕ} {w : Fin n → ℝ} {P : Fin n → Sym} {Y V : Fin n → Point2}

theorem differentiation (h : Proper w P) (Y V : Fin n → Point2) (i : Fin n) :
    Integrable (drift w P Y V i 0) ∧
    HasDerivAt (fun t => ∫ X, carried w P Y V i t X) (∫ X, drift w P Y V i 0 X) 0 := by
  let bound := fun X => w i*((P i).normal (Y i) X*major P Y (relative V i) X)
  have hm (t : ℝ) : Continuous (carried w P Y V i t) :=
    (continuous_const.mul ((h.pos i).smooth (Y i)).continuous).mul
      ((h.continuous _).log (fun X => (h.lower _ X).ne'))
  have hd : Continuous (drift w P Y V i 0) :=
    (continuous_const.mul ((h.pos i).smooth (Y i)).continuous).mul
      (continuous_velocity h _ _)
  apply hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=carried w P Y V i) (F':=drift w P Y V i) (s:=Ioo (-1:ℝ) 1) (bound:=bound)
    (Ioo_mem_nhds (by norm_num) (by norm_num))
    (Eventually.of_forall fun t => (hm t).aestronglyMeasurable)
    (by rw [carried_zero];exact term_integrable h _ _) hd.aestronglyMeasurable
  · filter_upwards with X t ht
    have ht' : |t| ≤ 1 := (abs_lt.mpr ht).le
    have hc := mul_nonneg (h.nonneg i) ((h.pos i).normal_pos (Y i) X).le
    rw [drift,Real.norm_eq_abs,abs_mul,abs_of_nonneg hc]
    exact (mul_le_mul_of_nonneg_left (velocity_le h _ _ _ ht') hc).trans_eq (mul_assoc _ _ _)
  · exact (major_integrable (h.pos i) (Y i) P Y (relative V i)).const_mul (w i)
  exact Eventually.of_forall fun X t _ => drift_id h Y V i t X

theorem drift_integral (h : Proper w P) (Y V : Fin n → Point2) :
    HasDerivAt (fun t => entropy w P (move Y V t))
      (∫ X, ∑ i, drift w P Y V i 0 X) 0 := by
  rw [integral_finsetSum _ (fun i _ => (differentiation h Y V i).1)]
  simp_rw [formula h]
  exact HasDerivAt.fun_sum (u:=Finset.univ) fun i _ => (differentiation h Y V i).2

theorem zero_mean {A : Sym} (ha : A.Pos) (Y V : Point2) :
    Mean volume 0 (fun X => A.normal Y X*coeff A Y V X) := by
  have hh := ha.variation_bound Y (le_max_left _ _) (le_max_right _ _)
  have hm (j : Fin 2) : Mean volume 0 (D j (A.normal Y)) :=
    ⟨hh.der j,(vanish_D j hh.smooth hh.integrable).integral_zero (hh.der j)⟩
  have hc := ((hm 0).scale (-V 0)).add ((hm 1).scale (-V 1))
  refine (hc.change_value (by ring)).congr (fun X => ?_)
  rw [ha.gradient,ha.gradient,coeff,dot2,Fin.sum_univ_two]
  ring

theorem cancel (h : Proper w P) (Y V : Fin n → Point2) :
    Mean volume 0 (numerator w (kernel P Y) (rate P Y V)) := by
  have hh := Mean.univ fun i => (zero_mean (h.pos i) (Y i) (V i)).scale (w i)
  refine (hh.change_value (by simp)).congr fun X => ?_
  simp only [numerator,kernel,rate,mul_assoc]

#print axioms drift_integral
#print axioms cancel

end Slide

end Arc

end
end Landau.Sharp
