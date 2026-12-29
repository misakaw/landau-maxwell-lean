module
public import Sharp.Rim29Track
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Rim
variable {d : ℕ}

open Landau.Sharp.Dual Dual.SplitHeat Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open Landau.Velocity.Walk
open March (Grid)
open Branch Stage Roll
open Flex (Mat)
open Trace29 (rotatedDiag rotatedFamily)
open scoped Matrix BigOperators
variable {μ : Measure (Space d)} {T r t h s : ℝ}
  {x z : Space d} {k : Fin d} {i n : ℕ} {A B : Mat d} {g : Grid T}
open Trace29 (pathHeatStep pathDriftStep physicalStepVariance rotatedPerturbation)
open BeamModel (beta)
variable {δ θ : ℝ} {a : Space d}
open Sway (Track)
open scoped MatrixOrder
variable {O : Fin g.size → Mat d}
variable {m : Mesh d T}

theorem motion_eq (hd : 2 ≤ d) (m : Mesh d T) (k : Fin d) (x : Space d)
    (δ : ℝ) (a : Space d) :
    (∑ i, (track m k x δ a).w i * ((track m k x δ a).H i)^2) = amplitude T k x ∧
    (∑ i, (track m k x δ a).w i * ((track m k x δ a).H i)^4) ≤ 3*(amplitude T k x)^2 := by
  obtain ⟨hs,hu⟩ := m.packet_moments k x hd
  simp only [track,amplitude,div_pow,← mul_div_assoc,← Finset.sum_div]
  refine ⟨congrArg (· / scale T^2) hs,
    (div_le_div_of_nonneg_right hu (show 0 ≤ scale T^4 by positivity)).trans_eq ?_⟩
  ring

theorem amplitude_nn (hd : 2 ≤ d) (ht : 0 ≤ T) (k : Fin d) (x : Space d) :
    0 ≤ amplitude T k x := by
  have ho := order_pos hd
  unfold amplitude Hot.transverse r2
  positivity

theorem recover_cov (hm : Match μ k δ a) (hd : 2 ≤ d) (hg : Flux.increasing g) (ht : 0 < T)
    (x : Space d) (i : Fin (Fintype.card (Flux.mesh μ g).Words)) :
    Sway.changeCov (fun _ => scale T) ((track (Flux.mesh μ g) k x δ a).C 1 i) =
      ((Flux.mesh μ g).packet k x).Q i := by
  let m := Flux.mesh μ g
  have he : (m.packet k x).Q i =
      rotatedFamily (axes m k i) (variance k m.grid δ a 1) :=
    hm.path hd hg x (Branch.enumerate m.Words i)
  have hp := (scale_range ht).1
  rw [he]
  ext b c
  rw [Sway.change_entry]
  change scale T * ((scale T ^2)⁻¹ •
    rotatedFamily (axes m k i) (variance k m.grid δ a 1)) b c * scale T = _
  rw [Matrix.smul_apply,smul_eq_mul]
  field_simp

theorem recover (hm : Match μ k δ a) (hd : 2 ≤ d) (hg : Flux.increasing g) (ht : 0 < T)
    (x : Space d) :
    Chime.restore (scale T) (track (Flux.mesh μ g) k x δ a) =
      (Flux.mesh μ g).packet k x := by
  let m := Flux.mesh μ g
  let R := track m k x δ a
  have hp := (scale_range ht).1
  have hc : (fun i => Sway.changeCov (fun _ => scale T) (R.C 1 i)) = (m.packet k x).Q :=
    funext (recover_cov hm hd hg ht x)
  have hy : (fun i => Sway.changeVec (fun _ => scale T) (R.Y 1 i)) = (m.packet k x).Y := by
    funext i b
    rw [Sway.change_coord]
    change scale T * ((scale T)⁻¹ • (m.packet k x).Y i) b = _
    rw [Pi.smul_apply,smul_eq_mul,mul_inv_cancel_left₀ hp.ne']
  have hh : (fun i => scale T*R.H i) = (m.packet k x).H :=
    funext fun i => mul_div_cancel₀ _ hp.ne'
  change Chime.restore (scale T) R = m.packet k x
  rw [Chime.restore,hc,hy,hh]
  rfl

#print axioms motion_eq
#print axioms recover

end Rim
end
end Landau.Sharp
