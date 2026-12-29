module
public import Sharp.Orientation29Step
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Orientation
variable {d : ℕ}

open Landau.Sharp.Dual Dual.SplitHeat Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open Landau.Velocity.Walk
open Roll (Sign Pair cold blade turn coldAngle)
open March (Grid)
open BeamModel (beta)
open Branch (Word)
open Hinge (course course_fixed Fixed)
open Flex (Mat)
open scoped BigOperators Matrix
variable {T h t α : ℝ} {k i j : Fin d} {x u z : Space d}
    {g : Grid T} {n : ℕ} {G : ℕ → Grid T}

def sincSq (d : ℕ) (h : ℝ) := Real.sinc (coldAngle d h/2)^2
def damping (d : ℕ) (h : ℝ) := -(1-beta d)*sincSq d h
def scaleSq (d : ℕ) (h : ℝ) := (d:ℝ)^2/order d/2*sincSq d h

theorem sincSq_cont (d : ℕ) : Continuous (sincSq d) := by
  have hs : Continuous Real.sinc := continuous_iff_continuousAt.mpr
    fun t => (Intrinsic.sinc_analytic t).continuousAt
  unfold sincSq coldAngle
  fun_prop

theorem damping_cont (d : ℕ) : Continuous (damping d) :=
  continuous_const.mul (sincSq_cont d)

theorem scaleSq_cont (d : ℕ) : Continuous (scaleSq d) :=
  continuous_const.mul (sincSq_cont d)

@[simp] theorem sincSq_zero (d : ℕ) : sincSq d 0 = 1 := by simp [sincSq,coldAngle]

theorem cosine (hd : 2 ≤ d) (hh : 0 ≤ h) :
    1-Real.cos (coldAngle d h) = h*scaleSq d h := by
  have he : coldAngle d h ^ 2 = 2*((d:ℝ)^2/order d*h/2) := by
    rw [Roll.cold_sq hd hh];ring
  rw [Intrinsic.cos_eq he,scaleSq,sincSq]
  ring

theorem mean_step (hd : 2 ≤ d) (hh : 0 ≤ h) (hx : x k = 0) (z : Space d) :
    (𝔼 p, projected k x z (coldAngle d h) p) =
      (1+h*damping d h)*(x ⬝ᵥ z) := by
  have hp : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hq := order_pos hd
  rw [projected_mean hx,cosine hd hh,scaleSq,damping,beta]
  field_simp
  unfold order
  ring

def offset (d : ℕ) (x z : Space d) := beta d * ((x ⬝ᵥ x)*(z ⬝ᵥ z))

theorem square_step (hd : 2 ≤ d) (hh : 0 ≤ h) (hx : x k = 0) (hz : z k = 0) :
    (𝔼 p, ((projected k x z (coldAngle d h) p)^2 - offset d x z)) =
      (1-2*h*sincSq d h)*((x ⬝ᵥ z)^2 - offset d x z) +
        (h*scaleSq d h)^2*defect k x z := by
  have hp : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hq := order_pos hd
  let _ : Nonempty (Fin d) := ⟨k⟩
  rw [Finset.expect_sub_distrib,Fintype.expect_const,projected_square hx hz,cosine hd hh,
    add_sub_right_comm]
  congr 1
  unfold offset scaleSq beta
  field_simp
  unfold order
  ring

#print axioms mean_step
#print axioms square_step

end Orientation
end
end Landau.Sharp
