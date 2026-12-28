module
public import Sharp.Residual28Base
public import Sharp.Coupon28Cold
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

namespace Delta

/-- One ordered pair in the angular part of the scalar residual. -/
def angle (V B A L z c m : ℝ) :=
  V*(c*m/2+A-z)^2 + B*(c*m/2+L-z)^2

theorem expand_angle (V B A L z c m : ℝ) :
    angle V B A L z c m =
      (A^2*V+L^2*B) - 2*z*(A*V+L*B) + z^2*(V+B) +
      c*(m*(A*V+L*B) - z*(m*(V+B))) + c^2/4*(m^2*(V+B)) := by
  unfold angle
  ring

theorem scalar_identity (q M V B A L D c e Z₀ Y₀ Y₁ T₁ S : ℝ) (hM : 0 < M) :
    -4*(A^2*V+L^2*B) + 2*q*Z₀ +
      (D^2/(2*M) + q*c^2/2*S + 2*c*(q*Y₁-e*(A*V+L*B))) -
      (2*A*(c*(2*(M-V)-M)+D-4*(A*V)+2*q*Y₀) -
       2*A^2*(2*(M-V)) - 4*c*L*B - 4*L^2*B) =
    2*M*(D/(2*M)-A)^2 +
      2*(q*Z₀-2*A*(q*Y₀)+A^2*M + c*q*(Y₁-A*T₁) + q*c^2/4*S) +
      2*c*((2-e)*(A*V+L*B) - A*(M-q*T₁)) := by
  field_simp
  ring

theorem off_star (k i j : Fin d) : off i j * star k j i = star k j i := by
  by_cases h : i=j
  · subst j; simp [star_diag]
  simp [off,h]

theorem off_star_sq (k i j : Fin d) :
    off i j * (star k j i)^2 = (star k j i)^2 := by rw [sq,← mul_assoc,off_star]

theorem off_constant (k i : Fin d) :
    (∑ j, Turn.missing k i j) = order d - ∑ j, star k i j := by
  simp only [Turn.missing,Finset.sum_sub_distrib,off_count]

theorem missing_load (hd : 2 ≤ d) (hs : Standard μ) (k i : Fin d) (t c A Y : ℝ) :
    2*c*(1/order d)*(∑ j, Turn.missing k i j * (Y-A*clockTemp μ t j)) =
    2*c*((2-drift (star k) i)*Y -
      A*(prescribed μ t i - (1/order d)*(∑ j, star k j i*clockTemp μ t j))) := by
  have he (j : Fin d) : Turn.missing k i j * (Y-A*clockTemp μ t j) =
      Turn.missing k i j*Y - A*(off i j*clockTemp μ t j-star k j i*clockTemp μ t j) := by
    rw [Turn.missing,star_symm k j i]
    ring
  simp only [he,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.sum_mul,
    off_sum,off_constant]
  rw [pres_temp hd hs,drift]
  have hq := order_pos hd
  field_simp
  ring

#print axioms scalar_identity
#print axioms missing_load

end Delta

end Dual

end
end Landau.Sharp
