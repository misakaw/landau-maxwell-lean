module
public import Sharp.Arch29Track
public import Sharp.Rim29Cloud
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Arch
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
open Branch Stage Roll
open Rim (Orth orbit later)
open Trace29 (pathHeatStep pathDriftStep rotatedFamily physicalStepVariance)
variable {m : Mesh d T} {w : m.Words}

def link (k : Fin d) (δ T : ℝ) (b : Fin d) := scale T * stretch k δ T b

theorem link_axis (k : Fin d) (δ T : ℝ) : link k δ T k = price d δ T := by
  simp [link,stretch,units,Vista.price,div_eq_mul_inv]

theorem match_cov (hT : 0 < T) (k : Fin d) (δ : ℝ) (Q : Mat d) :
    changeCov (stretch k δ T) Q =
      changeCov (link k δ T) ((scale T^2)⁻¹ • Q) := by
  have hp := Rectangle.positive hT
  ext a b
  rw [Sway.change_entry,Sway.change_entry,Matrix.smul_apply,smul_eq_mul,link,link]
  field_simp

theorem match_point (hT : 0 < T) (k : Fin d) (δ : ℝ) (z : Space d) :
    changeVec (stretch k δ T) z = changeVec (link k δ T) ((scale T)⁻¹ • z) := by
  have hp := Rectangle.positive hT
  funext b
  rw [Sway.change_coord,Sway.change_coord,Pi.smul_apply,smul_eq_mul,link]
  field_simp

theorem joined (hd : 4 ≤ d) (hT : 0 < T) (hδ : δ ∈ Icc 0 (scale T))
    (m : Mesh d T) (k : Fin d) (x M : Space d) :
    Chime.Joined k (price d δ T) (scale T) (track m k x δ M) (Rim.track m k x δ 0) := by
  have hp := Rectangle.positive hT
  refine ⟨rfl,rfl,link k δ T,subtract T δ k x (scale T),
    fun b => mul_pos hp (stretch_pos hd hT hδ k b),link_axis _ _ _,?_,?_⟩
  · funext i
    let w := Branch.enumerate m.Words i
    change spread m k w δ (scale T) = _
    rw [spread,raw_self m k w hd hT,scaleAt_self hT]
    exact match_cov hT k δ _
  funext i
  let w := Branch.enumerate m.Words i
  change point m k w x δ (scale T) = _
  rw [point,output_self m k w hd hT hδ,scaleAt_self hT]
  exact congrArg (· + subtract T δ k x (scale T)) (match_point hT k δ _)

theorem center (hd : 4 ≤ d) (hT : 0 < T) (hy : scale T ≤ 1/10)
    (hδ : δ ∈ Icc 0 (scale T))
    (m : Mesh d T) (k : Fin d) (x M : Space d) :
    Rim.center m k x δ = price d δ T*(track m k x δ M).value k (scale T) := by
  apply (joined hd hT hδ m k x M).value
  apply Rim.track_proper (by omega) hT ⟨hδ.1,hδ.2.trans hy⟩ _ (by constructor <;> norm_num)
  exact fun _ => by simpa using hδ.1

#print axioms joined
#print axioms center

end Arch
end
end Landau.Sharp
