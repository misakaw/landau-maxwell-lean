module
public import Sharp.Arch29Track
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Keel
variable {d : ℕ}

open Landau.Sharp.Dual Dual.SplitHeat Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open Landau.Velocity.Walk
open March (Grid)
open BeamModel (beta)
open Vista (clock damp cap normFactor chartUnit price Strip)
variable {T t r s u v ξ δ : ℝ} {i : ℕ} {g : Grid T}
open Flex (Mat)
open Sway (Track changeCov changeVec)
open scoped Matrix MatrixOrder
variable {x z L : Space d} {k : Fin d} {Q : Mat d}
open Branch (Mesh)
open Rim (Orth orbit later)
open Trace29 (pathHeatStep pathDriftStep rotatedFamily physicalStepVariance)
variable {m : Mesh d T} {w : m.Words}
open Arch (amount time start output point spread subtract scaleAt)
variable {ι : Type*} [Fintype ι] {J : Cloud ι d} {M : Space d} {ε η : ℝ}

def unit (b : Fin d) : Space d := Pi.single b 1

theorem expand (x : Space d) : (∑ b, x b • unit b) = x := by
  funext c
  simp [Finset.sum_apply,unit,Pi.single_apply]

theorem linear_expand (F : Space d →ₗ[ℝ] Space d) (x : Space d) :
    F x = ∑ b, x b • F (unit b) := by
  conv_lhs => rw [← expand x]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => map_smul _ _ _

def mean (m : Mesh d T) (k : Fin d) (w : m.Words) (δ ξ : ℝ) :
    Space d →ₗ[ℝ] Space d where
  toFun x := point m k w x δ ξ
  map_add' x z := by
    have ha : start T δ k (x+z) ξ = start T δ k x ξ + start T δ k z ξ := by
      funext b
      simp only [start,Pi.add_apply]
      ring
    have hb : subtract T δ k (x+z) ξ = subtract T δ k x ξ + subtract T δ k z ξ := by
      funext b
      simp only [subtract,Pi.add_apply]
      split <;> ring
    simp only [point,output,ha,hb,Matrix.mulVec_add,smul_add,changeVec]
    abel
  map_smul' r x := by
    have ha : start T δ k (r • x) ξ = r • start T δ k x ξ := by
      funext b
      simp only [start,Pi.smul_apply,smul_eq_mul]
      ring
    have hb : subtract T δ k (r • x) ξ = r • subtract T δ k x ξ := by
      funext b
      simp only [subtract,Pi.smul_apply,smul_eq_mul]
      split <;> ring
    simp only [point,output,ha,hb,Matrix.mulVec_smul,smul_add,changeVec,RingHom.id_apply]
    rw [smul_comm]

def velocity (m : Mesh d T) (k : Fin d) (w : m.Words) (δ ξ : ℝ) (M x : Space d)
    (b : Fin d) :=
  deriv (fun r => point m k w x δ r b) ξ - M b * point m k w x δ ξ b

theorem velocity_expand (hd : 4 ≤ d) (hT : 0 < T) (hg : Flux.increasing m.grid)
    (hξ : ξ ∈ Ioo (0:ℝ) 1) (hδ : δ ∈ Icc 0 (scale T))
    (k : Fin d) (w : m.Words) (M x : Space d) :
    velocity m k w δ ξ M x = ∑ b, x b • velocity m k w δ ξ M (unit b) := by
  funext a
  have he (r) : point m k w x δ r a =
      ∑ b, x b * point m k w (unit b) δ r a := by
    simpa only [mean, LinearMap.coe_mk, AddHom.coe_mk,Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] using congrFun (linear_expand (mean m k w δ r) x) a
  have hs := HasDerivAt.fun_sum (u:=Finset.univ)
    (fun b _ => ((Arch.point_diff hd hT hg hξ hδ k w (unit b) a).differentiableAt_one.hasDerivAt).const_mul (x b))
  simp only [velocity,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,he,hs.deriv,
    Finset.mul_sum,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

#print axioms linear_expand
#print axioms velocity_expand

end Keel
end
end Landau.Sharp
