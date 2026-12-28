module
public import Sharp.Arc28Gaussian
public import Sharp.AngleMix28PathDerivative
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


open AngleMix TiltMixed

namespace Sym

variable {P : Sym} {C : ℝ}

theorem Pos.smooth (hp : P.Pos) (Y : Point2) : ContDiff ℝ ∞ (P.normal Y) := by
  rw [← show affineGaussianDensity P.factor Y = P.normal Y from funext (hp.density_eq Y)]
  exact affineGaussianDensity_smooth _ _

theorem Pos.gradient (hp : P.Pos) (Y : Point2) (j : Fin 2) (X : Point2) :
    D j (P.normal Y) X = -(P.normal Y X*P.score Y X j) := by
  have hg : IsCoordinateGradient (P.normal Y) (fun Z i => -(P.normal Y Z*P.score Y Z i)) := by
    intro Z i
    simpa only [hp.density_eq,hp.score_eq] using
      affineGaussianDensity_hasDerivAt_coordinate P.factor Y Z i
  rw [D,coordinateGradient_fderiv _ _ hg (hp.smooth Y)]
  simp [dot2,e]

theorem Pos.gradient_cost (hp : P.Pos) (Y : Point2) (j : Fin 2)
    (ha : P.prec.a ≤ C) (hc : P.prec.c ≤ C) :
    ∃ G : Point2 → ℝ, Integrable G ∧ (∫ X, G X) ≤ 1+C ∧
      ∀ X, ‖D j (P.normal Y) X‖ ≤ G X := by
  have ht := analytic_integrals P hp Y 0 P
  have hh : ∃ c : ℝ, c ≤ C ∧
      Mean volume c (fun X => P.normal Y X*(P.score Y X j)^2) := by
    fin_cases j
    · exact ⟨_,ha,ht.hot⟩
    exact ⟨_,hc,ht.cold⟩
  obtain ⟨c,hc',hs⟩ := hh
  have hm := ht.unit.add hs
  refine ⟨_,hm.integrable,hm.value.trans_le (add_le_add le_rfl hc'),fun X => ?_⟩
  rw [hp.gradient,Real.norm_eq_abs,abs_neg,abs_mul,abs_of_pos (hp.normal_pos _ _)]
  have hi : |P.score Y X j| ≤ 1+(P.score Y X j)^2 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (P.score Y X j-1),sq_nonneg (P.score Y X j+1)]
  simpa only [mul_add,mul_one] using mul_le_mul_of_nonneg_left hi (hp.normal_pos Y X).le

theorem Pos.variation_bound (hp : P.Pos) (Y : Point2)
    (ha : P.prec.a ≤ C) (hc : P.prec.c ≤ C) : BVBound (P.normal Y) (1+C) := by
  have hh (i : Fin 2) : Integrable (D i (P.normal Y)) := by
    obtain ⟨G,hi,_,hb⟩ := hp.gradient_cost Y i ha hc
    have hm : Continuous (D i (P.normal Y)) :=
      ((hp.smooth Y).continuous_fderiv (by simp)).clm_apply continuous_const
    exact hi.mono' hm.aestronglyMeasurable (Eventually.of_forall hb)
  refine ⟨⟨hp.integrable Y,fun X => (hp.normal_pos _ _).le⟩,hp.smooth Y,(hp.normal_mass _).le,hh,?_⟩
  intro i
  obtain ⟨G,hi,ht,hb⟩ := hp.gradient_cost Y i ha hc
  exact (integral_mono (hh i).abs hi hb).trans ht

end Sym

#print axioms Sym.Pos.variation_bound

end Arc

end
end Landau.Sharp
