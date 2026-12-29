module
public import Sharp.Moment29Push
public import Sharp.Beryl29Undo
public import Sharp.Recursion29Marked
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Observation
variable {d : ℕ}

open Landau.Sharp.Dual Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open Recursion (Index State mean cov)
open March (Readout)
open Seed (Wick)
open Flex (Mat)
open scoped Matrix BigOperators
variable {n m : ℕ} {f g : Space d → ℝ} {U : Readout d}
    {A B Q : Mat d} {Y x : Space d} {i j k : Fin d}
variable {z : Space d}
open Dual.SplitHeat Landau.Velocity.Walk
open March (Grid)
open Branch (Word)
open Roll (Sign Pair Draw)
open Hinge (course course_fixed zip position covariance)
open Recursion (marked model)
open Keel (skeleton)
open Vista (Strip)
variable {T δ ξ v : ℝ} {g : Grid T} {c : Word g.size (Pair d)}
    {σ : Word g.size (Sign d)} {G : ℕ → Grid T} {a : ℕ → ℝ}

def turn (k : Fin d) (g : Grid T) (c : Word g.size (Pair d)) :=
  course k g c g.size

def visible (k : Fin d) (x : Space d) (g : Grid T) (δ ξ : ℝ)
    (w : Word g.size (Draw d)) :=
  Stage.read (Arch.point (skeleton d g) k w x δ ξ) (Arch.spread (skeleton d g) k w δ ξ)

def hidden (k : Fin d) (x : Space d) (g : Grid T) (δ ξ : ℝ)
    (c : Word g.size (Pair d)) (σ : Word g.size (Sign d)) :=
  Moment.image (visible k x g δ ξ (zip d _ (c,σ))) 0 (turn k g c)ᵀ

theorem turn_fixed (k : Fin d) (g : Grid T) (c : Word g.size (Pair d)) :
    Hinge.Fixed k (turn k g c) :=
  course_fixed _ _ _ _

theorem turn_eq (k : Fin d) (g : Grid T) (c : Word g.size (Pair d))
    (σ : Word g.size (Sign d)) :
    Beryl.orientation k g (zip d _ (c,σ)) = turn k g c := rfl

theorem hidden_wick (hu : Strip d T δ v) (hξ : ξ ∈ Ioc (0:ℝ) (scale T))
    (k : Fin d) (x : Space d) (g : Grid T)
    (c : Word g.size (Pair d)) (σ : Word g.size (Sign d)) :
    Wick (hidden k x g δ ξ c σ) (position k g c σ x δ ξ g.size)
      (covariance k g c σ δ ξ g.size) := by
  have hr := Ioc_subset_Icc_self hu.range
  have ht : ξ ∈ Ioo (0:ℝ) 1 := ⟨hξ.1,hξ.2.trans_lt (Hinge.scale_valid hu.time).2⟩
  let M := skeleton d g
  let w := zip d g.size (c,σ)
  have he : Stage.Ready (Arch.spread M k w δ ξ) :=
    Or.inr (Arch.spread_normalized M k w hu.dim hu.time hr ht (hξ.2.trans hu.short)).1
  have hw : Wick (visible k x g δ ξ w) (Arch.point M k w x δ ξ) (Arch.spread M k w δ ξ) :=
    he.wick _
  have hm : Arch.point M k w x δ ξ = turn k g c *ᵥ position k g c σ x δ ξ g.size :=
    Hinge.point_eq M k c σ hu.dim hu.time hr ht x
  have hc : Arch.spread M k w δ ξ =
      Hinge.carry (turn k g c) (covariance k g c σ δ ξ g.size) :=
    Hinge.spread_eq M k c σ hu.dim hu.time hr ht
  have ho : (turn k g c)ᵀ * turn k g c = 1 := (turn_fixed _ _ _).rev.orth
  have hh := Moment.wick_image hw 0 (turn k g c)ᵀ
  rw [hm,hc,Moment.affine,zero_add,Matrix.mulVec_mulVec,← Hinge.carry_mul,
    ho,Matrix.one_mulVec,Hinge.carry,one_mul,Matrix.transpose_one,mul_one] at hh
  exact hh

#print axioms turn_eq
#print axioms hidden_wick

end Observation
end
end Landau.Sharp
