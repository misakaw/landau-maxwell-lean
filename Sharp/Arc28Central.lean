module
public import Sharp.Arc28Fields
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

namespace Fields

variable {F G : Point2 → ℝ} {k : ℕ}

theorem shifted (hf : HasPolynomialGrowth F k) (Y : Point2) :
    HasPolynomialGrowth (fun X => F (X+Y)) k := by
  obtain ⟨C,hc,hf⟩ := hf
  have hy := r2_nonneg Y
  refine ⟨C*(2+2*r2 Y)^k,by positivity,fun X => (hf _).trans ?_⟩
  rw [mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (add_nonneg zero_le_one (r2_nonneg _))
    (by nlinarith only [mul_nonneg (r2_nonneg X) hy,r2_triangle X Y]) _) hc

theorem Quadratic.deriv_growth (hf : Quadratic F) (j : Fin 2) :
    HasPolynomialGrowth (D j F) 3 := by
  have h₀ := shifted hf.bound (e j)
  have h₁ := shifted hf.bound (-e j)
  obtain ⟨C,hc,hh⟩ := (h₀.add h₁.neg).const_mul (2⁻¹)
  refine ⟨C,hc,fun X => ?_⟩
  rw [hf.deriv,difference,div_eq_inv_mul,sub_eq_add_neg (F _),sub_eq_add_neg X]
  refine (hh X).trans (mul_le_mul_of_nonneg_left ?_ hc)
  exact pow_le_pow_right₀ (by linarith [r2_nonneg X]) (by decide)

theorem Linear.form (hf : Linear F) (hg : Linear G) (P : Sym) :
    Quadratic (fun X => P.form (F X) (G X)) :=
  ((hf.sq.scale P.a).add ((hf.scale (2*P.b)).mul hg)).add (hg.sq.scale P.c)

theorem linear_score (P : Sym) (Y : Point2) (j : Fin 2) :
    Linear (fun X => P.score Y X j) := by
  have h₀ := Linear.shift 0 (Y 0)
  have h₁ := Linear.shift 1 (Y 1)
  fin_cases j
  · exact (h₀.scale P.prec.a).add (h₁.scale P.prec.b)
  exact (h₀.scale P.prec.b).add (h₁.scale P.prec.c)

theorem quadratic_speed (P B : Sym) (Y m : Point2) : Quadratic (P.logSpeed B Y m) := by
  have h₀ := linear_score P Y 0
  have h₁ := linear_score P Y 1
  have hh := ((h₀.scale (m 0)).add (h₁.scale (m 1))).quad
  simp only [show P.logSpeed B Y m = fun X => dot2 m (P.score Y X)+
    (B.form (P.score Y X 0) (P.score Y X 1)-B.tracePair P.prec)/2 from rfl,
    dot2,Fin.sum_univ_two]
  exact hh.add (((h₀.form h₁ B).sub (Linear.constant (B.tracePair P.prec)).quad).half)

theorem quadratic_log {P : Sym} (hp : P.Pos) (Y : Point2) :
    Quadratic (fun X => Real.log (P.normal Y X)) := by
  let c := (Real.sqrt P.det)⁻¹*((Real.sqrt (Real.pi*2))⁻¹^2)
  have hc : 0 < c := by have := hp.2; unfold c; positivity
  have hh : (fun X => Real.log (P.normal Y X)) =
      fun X : Point2 => Real.log c-P.prec.form (X 0-Y 0) (X 1-Y 1)/2 := by
    funext X
    rw [Sym.normal,← mul_assoc,Real.log_mul hc.ne' (Real.exp_pos _).ne',Real.log_exp]
    ring
  rw [hh]
  exact (Linear.constant _).quad.sub
    (((Linear.shift 0 (Y 0)).form (Linear.shift 1 (Y 1)) P.prec).half)

theorem score_difference {P : Sym} (hp : P.Pos) (Y X : Point2) (j : Fin 2) :
    P.score Y X j = -difference (fun Z => Real.log (P.normal Y Z)) j X := by
  rw [← (quadratic_log hp Y).deriv,D_log j (hp.smooth Y) (fun Z => (hp.normal_pos Y Z).ne'),
    hp.gradient]
  have hh := (hp.normal_pos Y X).ne'
  field_simp

#print axioms quadratic_speed
#print axioms score_difference

end Fields

end Arc

end
end Landau.Sharp
