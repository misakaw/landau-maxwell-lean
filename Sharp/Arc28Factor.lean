module
public import Sharp.Arc28Normal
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

namespace Sym

def lowerMap (s b t : ℝ) (X : Point2) : Point2 :=
  ![s*X 0,(b*X 0+t*X 1)/s]

def lowerInv (s b t : ℝ) (Y : Point2) : Point2 :=
  ![Y 0/s,(s*Y 1-b*(Y 0/s))/t]

def lowerEquiv (s b t : ℝ) (hs : 0 < s) (ht : 0 < t) : Point2 ≃ₗ[ℝ] Point2 where
  toFun := lowerMap s b t
  invFun := lowerInv s b t
  left_inv X := by
    funext i
    fin_cases i <;> simp [lowerMap,lowerInv,hs.ne']
    field_simp
    ring
  right_inv X := by
    funext i
    fin_cases i <;> simp [lowerMap,lowerInv] <;> field_simp
    ring
  map_add' X Y := by
    funext i
    fin_cases i <;> simp [lowerMap] <;> ring
  map_smul' r X := by
    funext i
    fin_cases i <;> simp [lowerMap] <;> ring

def factor (P : Sym) : Point2 ≃L[ℝ] Point2 := by
  classical
  exact if h : P.Pos then
    (lowerEquiv (Real.sqrt P.a) P.b (Real.sqrt P.det) (Real.sqrt_pos.mpr h.1)
      (Real.sqrt_pos.mpr h.2)).toContinuousLinearEquiv
    else ContinuousLinearEquiv.refl ℝ _

variable {P : Sym}

theorem Pos.factor_apply (hp : P.Pos) (X : Point2) :
    P.factor X = lowerMap (Real.sqrt P.a) P.b (Real.sqrt P.det) X := by
  rw [factor,dite_eq_left hp]
  rfl

theorem Pos.inverse_apply (hp : P.Pos) (X : Point2) :
    P.factor.symm X = lowerInv (Real.sqrt P.a) P.b (Real.sqrt P.det) X := by
  rw [factor,dite_eq_left hp]
  rfl

theorem Pos.det_factor (hp : P.Pos) :
    LinearMap.det P.factor.toLinearEquiv.toLinearMap = Real.sqrt P.det := by
  have hs := Real.sqrt_pos.mpr hp.1
  rw [← LinearMap.det_toMatrix',Matrix.det_fin_two]
  change P.factor (Pi.single 0 1) 0 * P.factor (Pi.single 1 1) 1 -
    P.factor (Pi.single 1 1) 0 * P.factor (Pi.single 0 1) 1 = _
  simp [hp.factor_apply,lowerMap]
  field_simp

theorem Pos.jacobian (hp : P.Pos) : affineGaussianJac P.factor = (Real.sqrt P.det)⁻¹ := by
  rw [affineGaussianJac,hp.det_factor,abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]

end Sym

#print axioms Sym.Pos.inverse_apply
#print axioms Sym.Pos.jacobian

end Arc

end
end Landau.Sharp
