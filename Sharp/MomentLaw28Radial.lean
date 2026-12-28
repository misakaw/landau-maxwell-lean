module
public import Sharp.Poly28Operator
public import Sharp.HighLaw28UI
@[expose] public section

namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace MomentLaw28

open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

variable {d : ℕ}

def radialLift (F : ℝ → ℝ) : Space d → ℝ := fun x => F (r2 x)

theorem radialLift_smooth {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (radialLift (d := d) F) := by
  change ContDiff ℝ ∞ (F ∘ r2)
  exact hF.comp smooth_r2

theorem radialLift_D {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F)
    (i : Fin d) (x : Space d) :
    D i (radialLift (d := d) F) x = deriv F (r2 x) * (2*x i) := by
  have hc := ((hF.differentiable (by simp) (r2 x)).hasDerivAt.comp_hasFDerivAt x
    (smooth_r2.differentiable (by simp) x).hasFDerivAt).fderiv
  have hD : D i (radialLift (d := d) F) x = deriv F (r2 (d := d) x) * D i (r2 (d := d)) x := by
    change fderiv ℝ (F ∘ r2) x (e i) = _
    rw [hc]
    rfl
  rw [hD, D_r2]

theorem radialLift_D2 {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F)
    (i j : Fin d) (x : Space d) :
    D i (D j (radialLift (d := d) F)) x =
      deriv (deriv F) (r2 x) * (2*x i) * (2*x j) +
        deriv F (r2 x) * (2*(if i = j then (1:ℝ) else 0)) := by
  have hF' : ContDiff ℝ ∞ (deriv F) := hF.iterate_deriv 1
  have hG : ContDiff ℝ ∞ (fun y : Space d => deriv F (r2 y)) := hF'.comp smooth_r2
  have hX : ContDiff ℝ ∞ (fun y : Space d => 2*y j) :=
    contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin d => ℝ) j)
  have hDj : D j (radialLift (d := d) F) =
      fun y => deriv F (r2 y) * (2*y j) := by
    funext y
    exact radialLift_D hF j y
  rw [hDj, D_mul i x hG hX]
  have hleft : D i (fun y : Space d => deriv F (r2 y)) x =
      deriv (deriv F) (r2 x) * (2*x i) :=
    radialLift_D hF' i x
  have hright : D i (fun y : Space d => 2*y j) x =
      2*(if i = j then (1:ℝ) else 0) := by
    rw [D_mul i x contDiff_const (contDiff_apply ℝ (fun _ : Fin d => ℝ) j),
      D_const, zero_mul, D_coord]
    simp
  rw [hleft,hright]

theorem radialLift_backward (M : Fin d → ℝ)
    {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (x : Space d) :
    Landau.Velocity.backward M (radialLift (d := d) F) x =
      (2*(∑ i, M i) - 2*r2 x) * deriv F (r2 x) +
        4*(∑ i, M i*(x i)^2) * deriv (deriv F) (r2 x) := by
  unfold Landau.Velocity.backward
  rw [laplace_weights]
  have hrot (i j : Fin d) : rot i j (radialLift (d := d) F) = fun _ => 0 := by
    funext y
    unfold rot
    rw [radialLift_D hF j y,radialLift_D hF i y]
    ring
  have hrot2 (i j : Fin d) (y : Space d) :
      rot i j (rot i j (radialLift (d := d) F)) y = 0 := by
    rw [hrot i j]
    change y i * D j (fun _ : Space d => (0:ℝ)) y -
      y j * D i (fun _ : Space d => (0:ℝ)) y = 0
    rw [D_const,D_const]
    ring
  have hhalf : half (fun i j => rot i j (rot i j (radialLift (d := d) F)) x) = 0 := by
    unfold half
    simp [hrot2]
  have hdiag : (∑ i, M i * D i (D i (radialLift (d := d) F)) x) =
      2*(∑ i, M i)*deriv F (r2 x) +
        4*(∑ i, M i*(x i)^2)*deriv (deriv F) (r2 x) := by
    calc
      _ = ∑ i, (M i * (2*deriv F (r2 x)) +
          M i*(4*(x i)^2*deriv (deriv F) (r2 x))) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [radialLift_D2 hF]
        simp
        ring
      _ = (∑ i, M i) * (2*deriv F (r2 x)) +
          (∑ i, M i*(x i)^2) * (4*deriv (deriv F) (r2 x)) := by
        rw [Finset.sum_add_distrib]
        congr 1
        · rw [← Finset.sum_mul]
        · calc
            (∑ i, M i*(4*(x i)^2*deriv (deriv F) (r2 x))) =
                ∑ i, (M i*(x i)^2)*(4*deriv (deriv F) (r2 x)) := by
                  apply Finset.sum_congr rfl
                  intro i hi
                  ring
            _ = (∑ i, M i*(x i)^2)*(4*deriv (deriv F) (r2 x)) := by
              rw [← Finset.sum_mul]
      _ = 2*(∑ i, M i)*deriv F (r2 x) +
          4*(∑ i, M i*(x i)^2)*deriv (deriv F) (r2 x) := by ring
  have heuler : euler (radialLift (d := d) F) x = 2*r2 x*deriv F (r2 x) := by
    unfold euler
    calc
      _ = ∑ i, (2*(x i)^2*deriv F (r2 x)) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [radialLift_D hF]
        ring
      _ = (∑ i, 2*(x i)^2) * deriv F (r2 x) := by
        rw [Finset.sum_mul]
      _ = 2*r2 x*deriv F (r2 x) := by
        rw [← Finset.mul_sum]
        simp only [r2]
  rw [hhalf,hdiag,heuler]
  ring

end MomentLaw28

end
end Landau.Sharp
