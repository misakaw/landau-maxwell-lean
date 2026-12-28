module
public import Sharp.Arc28Mass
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
variable {n : ℕ} {w : Fin n → ℝ} {P : Fin n → Sym} {Y : Fin n → Point2}

def ensemble (w : Fin n → ℝ) (P : Fin n → Sym) (Y : Fin n → Point2) (X : Point2) :=
  ∑ i, w i*(P i).normal (Y i) X

def entropy (w : Fin n → ℝ) (P : Fin n → Sym) (Y : Fin n → Point2) :=
  ∫ X, entropyIntegrand (ensemble w P Y) X

structure Proper (w : Fin n → ℝ) (P : Fin n → Sym) : Prop where
  nonneg : ∀ i, 0 ≤ w i
  mass : ∑ i, w i = 1
  pos : ∀ i, (P i).Pos

namespace Proper

theorem affine (h : Proper w P) (Y : Fin n → Point2) :
    ensemble w P Y = finiteAffineGaussianDensity w (fun i => (P i).factor) Y := by
  funext X
  simp only [ensemble,finiteAffineGaussianDensity,fun i => (h.pos i).density_eq]

theorem lower (h : Proper w P) (Y : Fin n → Point2) (X : Point2) :
    0 < ensemble w P Y X := by
  rw [h.affine]
  apply finiteAffineGaussianDensity_pos _ _ _ _ h.nonneg
  by_contra! he
  have hh := Finset.sum_nonpos (s:=Finset.univ) (fun i _ => he i)
  rw [h.mass] at hh
  norm_num at hh

theorem bound (h : Proper w P) (Y : Fin n → Point2) (X : Point2) :
    ensemble w P Y X ≤ ∑ i, w i*(P i).ceiling :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ((h.pos i).upper_bound _ _) (h.nonneg i)

theorem continuous (h : Proper w P) (Y : Fin n → Point2) : Continuous (ensemble w P Y) := by
  rw [h.affine]
  exact (finiteAffineGaussianDensity_smooth _ _ _).continuous

theorem integrable (h : Proper w P) (Y : Fin n → Point2) : Integrable (ensemble w P Y) :=
  integrable_finsetSum _ (fun i _ => ((h.pos i).integrable (Y i)).const_mul (w i))

theorem integral (h : Proper w P) (Y : Fin n → Point2) :
    (∫ X, ensemble w P Y X) = 1 := by
  unfold ensemble
  rw [integral_finsetSum _ (fun i _ => ((h.pos i).integrable (Y i)).const_mul (w i))]
  simp only [integral_const_mul,fun i => (h.pos i).normal_mass,mul_one,h.mass]

theorem second (h : Proper w P) (Y : Fin n → Point2) :
    Integrable (fun X => r2 X*ensemble w P Y X) := by
  simp only [ensemble,Finset.mul_sum]
  apply integrable_finsetSum
  intro i _
  convert ((h.pos i).second (Y i)).const_mul (w i) using 1
  funext X
  ring

theorem square (h : Proper w P) (Y : Fin n → Point2) :
    Integrable (fun X => (ensemble w P Y X)^(2:ℝ)) := by
  simp only [Real.rpow_two]
  exact ((h.integrable Y).const_mul (∑ i, w i*(P i).ceiling)).mono'
    ((h.continuous Y).pow 2).aestronglyMeasurable
    (Eventually.of_forall fun X => by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),sq]
      exact mul_le_mul_of_nonneg_right (h.bound _ _) (h.lower _ _).le)

theorem entropy_integrable (h : Proper w P) (Y : Fin n → Point2) :
    Integrable (entropyIntegrand (ensemble w P Y)) := by
  have hh : EntropyControl (ensemble w P Y) 2
      (∫ X, (ensemble w P Y X)^(2:ℝ)) (∫ X, r2 X*ensemble w P Y X) :=
    ⟨h.integrable Y,fun X => (h.lower Y X).le,⟨h.square Y,le_rfl⟩,h.second Y,le_rfl⟩
  exact hh.integrable_entropy (by norm_num)

end Proper

#print axioms Proper.integral
#print axioms Proper.entropy_integrable

end Arc

end
end Landau.Sharp
