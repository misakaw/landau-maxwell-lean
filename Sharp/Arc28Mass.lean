module
public import Sharp.Arc28Density
public import Landau.EntropyContinuity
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

theorem translated_coord {f : Point2 → ℝ} (hf : GaussTerm f) (Y : Point2)
    (L : Point2 ≃L[ℝ] Point2) (j : Fin 2) :
    GaussTerm (fun Z => (Y+L Z) j*f Z) := by
  have he (Z : Point2) :
      Z 0 • L (e 0)+Z 1 • L (e 1) = L Z := by
    simpa only [Fin.sum_univ_two] using! expand_linear L.toLinearEquiv.toLinearMap Z
  have hg := (hf.scale (Y j)).plus
    (((hf.coord 0).scale (L (e 0) j)).plus ((hf.coord 1).scale (L (e 1) j)))
  convert hg using 1
  funext Z
  rw [← he]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem translated_second (Y : Point2) (L : Point2 ≃L[ℝ] Point2) :
    Integrable (fun Z => gauss 1 Z*r2 (Y+L Z)) := by
  have hh (j : Fin 2) := translated_coord
    (translated_coord (GaussTerm.normal zero_lt_one) Y L j) Y L j
  convert ((hh 0).plus (hh 1)).integrable using 1
  funext Z
  rw [r2,Fin.sum_univ_two]
  ring

namespace Sym

variable {P : Sym}

theorem Pos.normal_mass (hp : P.Pos) (Y : Point2) :
    (∫ X, P.normal Y X) = 1 := by
  simpa only [hp.density_eq,mul_one,integral_gauss 2 zero_lt_one] using
    integral_affineGaussianDensity_mul P.factor Y (fun _ => 1)

theorem Pos.integrable (hp : P.Pos) (Y : Point2) : Integrable (P.normal Y) := by
  by_contra h
  exact one_ne_zero ((hp.normal_mass Y).symm.trans (integral_undef h))

theorem Pos.second (hp : P.Pos) (Y : Point2) : Integrable (fun X => r2 X*P.normal Y X) := by
  have ha := integrable_gauss 2 zero_lt_one
  have ht := translated_second Y P.factor
  have hh := integral_affineGaussianDensity_mul P.factor Y (fun X => 1+r2 X)
  simp only [hp.density_eq,mul_add,mul_one] at hh
  rw [integral_add ha ht,integral_gauss 2 zero_lt_one] at hh
  have hu := integral_nonneg (μ:=volume) (fun z => mul_nonneg (gauss_pos z zero_lt_one).le (r2_nonneg (Y+P.factor z)))
  have hi : Integrable (fun X => P.normal Y X + P.normal Y X*r2 X) := by
    by_contra he
    exact (add_pos_of_pos_of_nonneg zero_lt_one hu).ne' (hh.symm.trans (integral_undef he))
  convert hi.sub (hp.integrable Y) using 1
  funext X
  simp only [Pi.sub_apply]
  ring

def ceiling (P : Sym) := (Real.sqrt P.det)⁻¹*(Real.sqrt (Real.pi*2))⁻¹^2

theorem Pos.upper_bound (hp : P.Pos) (Y X : Point2) : P.normal Y X ≤ P.ceiling := by
  rw [← hp.density_eq,affineGaussianDensity,hp.jacobian,ceiling]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa only [mul_one] using gauss_bound (P.factor.symm (X-Y)) zero_lt_one

end Sym

#print axioms Sym.Pos.second
#print axioms Sym.Pos.normal_mass

end Arc

end
end Landau.Sharp
