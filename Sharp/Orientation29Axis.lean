module
public import Sharp.Orientation29Limit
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

theorem factor_last (hd : 4 ≤ d) (hG : March.Fine G) :
    Tendsto (fun m => factor d (G m) (G m).size) atTop
      (𝓝 (Vista.rho (beta d) T)) := by
  have hf := factor_limit hd hG (I:=fun m => (G m).size) (fun _ => le_rfl)
  simp only [March.Grid.last] at hf
  exact tendsto_iff_dist_tendsto_zero.mpr (by
    simp only [Real.dist_eq]
    simpa only [abs_zero] using hf.abs)

def last (k : Fin d) (g : Grid T) (c : Word g.size (Pair d)) :=
  course k g c g.size

theorem first_axis (hd : 4 ≤ d) (hG : March.Fine G) (hx : x k = 0) (z : Space d) :
    Tendsto (fun m => 𝔼 c, (last k (G m) c *ᵥ x) ⬝ᵥ z) atTop
      (𝓝 (Vista.rho (beta d) T * (x ⬝ᵥ z))) := by
  have he (g : Grid T) : (𝔼 c, (last k g c *ᵥ x) ⬝ᵥ z) = factor d g g.size * (x ⬝ᵥ z) :=
    mean_projection (by omega) hx z le_rfl
  simp only [he]
  exact (factor_last hd hG).mul_const _

theorem second_axis (hd : 2 ≤ d) (hG : March.Fine G) (hx : x k = 0) (hz : z k = 0) :
    Tendsto (fun m => 𝔼 c, ((last k (G m) c *ᵥ x) ⬝ᵥ z)^2) atTop
      (𝓝 (Real.exp (-2*T)*((x ⬝ᵥ z)^2-offset d x z) + offset d x z)) := by
  let _ : Nonempty (Fin d) := ⟨k⟩
  have he (g : Grid T) : square k g x z g.size + offset d x z =
      𝔼 c, ((last k g c *ᵥ x) ⬝ᵥ z)^2 := by
    rw [square,Finset.expect_sub_distrib,Fintype.expect_const,sub_add_cancel]
    rfl
  simp only [← he]
  exact (square_limit hd hG hx hz).add_const _

theorem axial (hd : 2 ≤ d) (hG : March.Fine G) (hx : x k = 0) :
    Tendsto (fun m => 𝔼 c, ((last k (G m) c *ᵥ x) ⬝ᵥ x)^2) atTop
      (𝓝 ((beta d + (1-beta d)*(1-scale T))*(x ⬝ᵥ x)^2)) := by
  have he : (beta d + (1-beta d)*(1-scale T))*(x ⬝ᵥ x)^2 =
      Real.exp (-2*T)*((x ⬝ᵥ x)^2-offset d x x) + offset d x x := by
    unfold offset scale
    ring
  rw [he]
  exact second_axis hd hG hx hx

#print axioms first_axis
#print axioms axial

end Orientation
end
end Landau.Sharp
