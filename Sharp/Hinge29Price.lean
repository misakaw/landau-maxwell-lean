module
public import Sharp.Hinge29Jet
public import Sharp.Hinge29Isometry
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Hinge
variable {d : ℕ}

open Flex (Mat)
open Rim (Orth orbit)
open Matrix (vecMulVec)
open Roll (blade turn unit)
open scoped Matrix
variable {A B O Q : Mat d} {x u z : Space d} {i j k : Fin d}
    {a b c t h s r α : ℝ}
open Landau.Sharp.Dual Dual.SplitHeat Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open Landau.Velocity.Walk
open March (Grid)
open BeamModel (beta)
open Intrinsic
variable {T ξ l θ δ : ℝ}
open Roll (Draw Pair Sign cold coldAngle hot hotAngle)
open Branch (Word Mesh)
variable {g : Grid T} {m : Mesh d T} {w : m.Words} {n N : ℕ}
open Arch (time amount)
open Vista (hotAt coldAt normFactor)
open Flex (HasMatDerivAt HasPointDerivAt)
open Keel (low high secant)
def terminalScale (k : Fin d) (T δ ξ : ℝ) :=
  diag k (Vista.chartUnit d (amount T δ ξ) (time ξ))
    (Real.sqrt (Vista.cap d (amount T δ ξ) (time ξ)))

def precision (k : Fin d) (T δ ξ : ℝ) (Q : Mat d) :=
  let D := terminalScale k T δ ξ
  carry D (secant (low d T δ ξ) (high d T δ ξ) (carry D Q))

theorem Fixed.scale (ho : Fixed k O) (T δ ξ : ℝ) :
    O * terminalScale k T δ ξ = terminalScale k T δ ξ * O :=
  ho.diag_comm _ _

theorem basis_end (hd : 4 ≤ d) (hT : 0 < T) (hδ : δ ∈ Icc (0:ℝ) (scale T))
    (hξ : ξ ∈ Ioo (0:ℝ) 1) (k : Fin d) (g : Grid T) (c : Word g.size (Pair d)) :
    bases k g c δ ξ g.size = course k g c g.size * terminalScale k T δ ξ := by
  rw [bases,toRaw,show node d g g.size = 1 from (grid hd hT g).last,
    instant_one hd,sub_self,neg_zero,Real.exp_zero,one_smul,frame,
    instant_one hd,hot_end hd hξ,cold_end hd (relative_mem hT hδ) hξ]
  rfl

variable (hd : 4 ≤ d) (hT : 0 < T) (hδ : δ ∈ Icc (0:ℝ) (scale T))
    (hξ : ξ ∈ Ioo (0:ℝ) 1) (m : Mesh d T) (k : Fin d)
    (c : Word m.grid.size (Pair d)) (σ : Word m.grid.size (Sign d))
include hd hT hδ hξ

theorem kernel_eq :
    Keel.kernel m k δ ξ (zip d _ (c,σ)) =
      carry (course k m.grid c m.grid.size)
        (precision k T δ ξ (covariance k m.grid c σ δ ξ m.grid.size)) := by
  have he (V : Mat d) : Sway.changeCov (Arch.units k (amount T δ ξ) (time ξ)) V =
      carry (terminalScale k T δ ξ) V := by
    rw [Sway.changeCov,carry,terminalScale,diag,Matrix.diagonal_transpose]
    rfl
  have ho := course_fixed k m.grid c m.grid.size
  rw [Keel.kernel,he,raw_eq hd hT hδ ⟨hξ.1.le,hξ.2⟩,basis_end hd hT hδ hξ,
    carry_mul,ho.secant,← carry_mul,← ho.scale,carry_mul]
  rfl

theorem velocity_eq (a b : ℝ) (x : Space d) :
    Keel.velocity m k (zip d _ (c,σ)) δ ξ (split k a b) x =
      course k m.grid c m.grid.size *ᵥ adjusted k a b
        (position k m.grid c σ x δ ξ m.grid.size)
        (dotPosition k m.grid c σ x δ ξ m.grid.size) := by
  rw [← (course_fixed _ _ _ _).adjusted,← point_eq m k c σ hd hT hδ hξ]
  funext i
  rw [Keel.velocity,(point_deriv hd hT hδ hξ m k c σ x i).deriv,
    adjusted,Pi.sub_apply,diag,Matrix.mulVec_diagonal]

theorem residual_eq (a b : ℝ) :
    Keel.residual m k (zip d _ (c,σ)) δ ξ (split k a b) =
      carry (course k m.grid c m.grid.size) (corrected k a b
        (covariance k m.grid c σ δ ξ m.grid.size)
        (dotCovariance k m.grid c σ δ ξ m.grid.size)) := by
  rw [← (course_fixed _ _ _ _).corrected,← spread_eq m k c σ hd hT hδ hξ]
  ext i j
  rw [Keel.residual,Matrix.of_apply,(spread_deriv hd hT hδ hξ m k c σ i j).deriv,
    corrected_entry]

#print axioms kernel_eq
#print axioms velocity_eq
#print axioms residual_eq

end Hinge
end
end Landau.Sharp
