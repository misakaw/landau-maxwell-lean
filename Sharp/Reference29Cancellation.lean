module
public import Sharp.Reference29Collapse
public import Sharp.Orientation29Limit
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Reference
variable {d : ℕ}

open Landau.Sharp.Dual Dual.SplitHeat Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open Landau.Velocity.Walk
open Roll (Sign Pair)
open Branch (Word)
open March (Grid)
open Vista (hotAt coldAt)
open Flex (Mat)
open Hinge (node root course)
open Intrinsic (initial)
open Recursion (Index State mean cov pack shadow model tilt)
open Matrix (vecMulVec)
open BeamModel (beta)
open scoped BigOperators Matrix
variable {T δ l b r θ : ℝ} {k i j : Fin d} {x u z : Space d}
    {g : Grid T} {σ : Word g.size (Sign d)} {n : ℕ} {w : ℕ → Space d}
open Moment (Statistic Represents)
open Landau.Sharp.Orientation (factor atStep)
open Observation (signedMean base)
variable {F : Statistic d} {p : Space d → ℝ} {G : ℕ → Grid T}
    {v : ℝ} {a : ℕ → ℝ} {c : Word g.size (Pair d)}
open Landau.Sharp.Orientation (damping)
open Hinge (gain)
open Vista (rho clock)
variable {φ I : ℕ → ℕ}

def coefficient (d : ℕ) (T : ℝ) :=
  Real.sqrt (clock (beta d) T) / scale T

theorem speed_eq (hd : 4 ≤ d) (hT : 0 < T) (s : ℝ) :
    Intrinsic.speed d (scale T) (Arch.fraction d T s) =
      ((rho (beta d) s)^2)⁻¹ := by
  have he : Arch.fraction d T s * Intrinsic.width d (scale T) = clock (beta d) s := by
    rw [Intrinsic.width,Arch.time_scale,Arch.fraction,div_mul_cancel₀ _ (Arch.clock_pos hd hT).ne']
  rw [Intrinsic.speed,Intrinsic.distance,he,Vista.rho_sq]
  exact congrArg Inv.inv (Arch.cutoff_clock hd s)

theorem cancellation (hd : 4 ≤ d) (hT : 0 < T) (g : Grid T) (i : ℕ) :
    gain d T (node d g i) 0 * rho (beta d) (g.time i) = coefficient d T := by
  have hp : 0 < rho (beta d) (g.time i) := Real.exp_pos _
  rw [Hinge.gain,zero_pow (by decide : (2:ℕ) ≠ 0),Intrinsic.pace_at,node,speed_eq hd hT,
    Real.sqrt_inv,Real.sqrt_sq hp.le,div_mul_eq_mul_div,mul_assoc,inv_mul_cancel₀ hp.ne',
    mul_one,Intrinsic.width,Arch.time_scale]
  rfl

theorem multiplier_eq (hd : 4 ≤ d) (hT : 0 < T) (g : Grid T) (i : ℕ) :
    multiplier d g i = (1+g.dt i*damping d (g.dt i)) *
      (coefficient d T + gain d T (node d g i) 0 *
        (factor d g i-rho (beta d) (g.time i))) := by
  rw [multiplier,factor,← cancellation hd hT g i]
  ring

theorem multiplier_limit (hd : 4 ≤ d) (hT : 0 < T) (hg : March.Fine G)
    (hφ : Tendsto φ atTop atTop) (hi : ∀ m, I m < (G (φ m)).size)
    (hr : r ∈ Icc (0:ℝ) 1) (ht : Tendsto (fun m => node d (G (φ m)) (I m)) atTop (𝓝 r)) :
    Tendsto (fun m => multiplier d (G (φ m)) (I m)) atTop (𝓝 (coefficient d T)) := by
  have hg' : March.Fine (G ∘ φ) := fun _ he => hφ.eventually (hg _ he)
  have hf := Orientation.factor_limit (I:=I) hd hg' (fun m => (hi m).le)
  have hp := (Recursion.gain_cont hd hT hr).tendsto.comp
    (ht.prodMk_nhds (tendsto_const_nhds (x:=(0:ℝ))))
  have hh : Tendsto (fun m => (G (φ m)).dt (I m)) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε he => ?_
    filter_upwards [hg' _ he] with m hm
    rw [Real.dist_eq,sub_zero,abs_of_nonneg ((G _).nonneg (hi m))]
    exact hm _ (hi m)
  have hu := (hh.mul (((Orientation.damping_cont d).tendsto 0).comp hh)).const_add 1
  simp only [multiplier_eq hd hT]
  simpa only [Function.comp_apply,zero_mul,add_zero,mul_zero,one_mul] using
    hu.mul ((hp.mul hf).const_add (coefficient d T))

#print axioms cancellation
#print axioms multiplier_limit

end Reference
end
end Landau.Sharp
