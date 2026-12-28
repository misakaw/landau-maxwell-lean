module
public import Sharp.Arc28Change
public import Sharp.Arc28Superpose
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
variable {n : ℕ} {w : Fin n → ℝ} {P : Fin n → Sym}

theorem Proper.stretch (h : Proper w P) (hu : 0 < u) (hv : 0 < v) :
    Proper w (fun i => (P i).stretch u v) :=
  ⟨h.nonneg,h.mass,fun i => (h.pos i).stretch hu hv⟩

theorem ensemble_reframe (w : Fin n → ℝ) (P : Fin n → Sym)
    (hu : 0 < u) (hv : 0 < v) (C : Point2) (Y : Fin n → Point2) (X : Point2) :
    ensemble w (fun i => (P i).stretch u v) (fun i => reframe u v C (Y i))
      (reframe u v C X) = (u*v)⁻¹*ensemble w P Y X := by
  simp only [ensemble,normal_reframe _ hu hv,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem Proper.entropy_reframe (h : Proper w P) (hu : 0 < u) (hv : 0 < v)
    (C : Point2) (Y : Fin n → Point2) :
    entropy w (fun i => (P i).stretch u v) (fun i => reframe u v C (Y i)) =
      entropy w P Y-Real.log (u*v) := by
  have hp := mul_pos hu hv
  let g := ensemble w (fun i => (P i).stretch u v) (fun i => reframe u v C (Y i))
  have hh (X : Point2) :
      entropyIntegrand g (reframe u v C X) = (u*v)⁻¹*
        (entropyIntegrand (ensemble w P Y) X-Real.log (u*v)*ensemble w P Y X) := by
    unfold g entropyIntegrand
    rw [ensemble_reframe w P hu hv,Real.log_mul (inv_pos.mpr hp).ne' (h.lower Y X).ne',Real.log_inv]
    ring
  apply mul_left_cancel₀ (inv_pos.mpr hp).ne'
  change (u*v)⁻¹ * (∫ X, entropyIntegrand g X) = _
  rw [← integral_reframe hu hv C]
  simp_rw [hh]
  rw [integral_const_mul,integral_sub (h.entropy_integrable _) ((h.integrable _).const_mul _),
    integral_const_mul,h.integral,mul_one]
  rfl

#print axioms Proper.entropy_reframe

end Arc

end
end Landau.Sharp
