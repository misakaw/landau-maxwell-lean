module
public import Sharp.TriMoment28CoMove
public import Sharp.TriMoment28Root
@[expose] public section
namespace Landau.Sharp.TriMoment
noncomputable section
open Digits.Uni
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

open Set Filter Topology
variable {h q c : ℝ} {ι : Type}

namespace Rotation
open Arc (Speed)
open Estimates (velocity)
open scoped Matrix

variable {x z s : ℝ} {Q : ℝ → ℝ} {N : ℕ}

/-- Entrywise velocity with respect to width. The clock parameter changes
simultaneously at every node. -/
theorem MatrixMotion.entry {W : ℝ → State} (hW : MatrixMotion x z W)
    (i j : Fin 3) :
    Speed x z (fun r => mat (W r) i j) (dmat (W x) i j) := by
  fin_cases i <;> fin_cases j
  · exact hW.a
  · exact hW.b
  · exact hW.c
  · exact hW.b
  · exact hW.d
  · exact hW.e
  · exact hW.c
  · exact hW.e
  · exact hW.a.neg.sub hW.d

theorem Grid.width_speed (g : Grid x z Q) :
    Speed x z (fun r => Estimates.width (Q r)) (velocity (Q x)) := by
  apply ((Speed.const 1).sub (g.motion.pow 4)).change
  unfold velocity
  norm_num
  ring

theorem Grid.cov_move (g : Grid x z Q) (gx : 1/2 < Q x) (hn : 0 < N) (σ : Pattern N) :
    Evolves x z (fun r => baseCov (Q r) N σ) (covFlow (Q x) N σ) := by
  let W := fun r => terminal rule Cov.model (Q r) N σ
  have hm : MatrixMotion x z W := g.covariances hn N σ
  have hx : ∀ᶠ r in 𝓝 x, Q r ∈ Ioo (1/2:ℝ) 1 :=
    (HasDerivAt.continuousAt g.motion).eventually (Ioo_mem_nhds gx g.band.2)
  intro i j
  have he := ((g.width_speed.scale ((1 : TriGauss.Mat) i j)).add (hm.entry i j))
  have hh := he.change (show (1 : TriGauss.Mat) i j * velocity (Q x) + dmat (W x) i j =
      covFlow (Q x) N σ i j by
    rw [covFlow,flowSigma,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,mul_comm])
  apply HasDerivAt.congr_of_eventuallyEq hh
  filter_upwards [hx] with r hr
  have hs := sigma_cov (q:=Q r) ⟨hr.1.le,hr.2⟩ hn σ
  change baseCov (Q r) N σ i j = (1 : TriGauss.Mat) i j * Estimates.width (Q r) + mat (W r) i j
  rw [← hs,sigma,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,mul_comm]

theorem root_strict (hs : s ∈ Ioc (0:ℝ) (77/1521)) : 1/2 < root s := by
  linarith only [(root_band hs).1]

theorem width_speed_cov (hs : s ∈ Ioc (0:ℝ) (77/1521)) (hn : 0 < N)
    (σ : Pattern N) (i j : Fin 3) :
    HasDerivAt (fun r => baseCov (root r) N σ i j)
      (covFlow (root s) N σ i j / velocity (root s)) s :=
  (grid_root hs).cov_move (root_strict hs) hn σ i j

theorem width_speed_col (hs : s ∈ Ioc (0:ℝ) (77/1521)) (hn : 0 < N)
    (σ : Pattern N) {i : ℕ} (hi : i < 3) (j : Fin 3) :
    HasDerivAt (fun r => col (root r) N σ i j)
      (dcol (root s) N σ i j / velocity (root s)) s :=
  (grid_root hs).move hn σ hi j

end Rotation

#print axioms Rotation.width_speed_cov
#print axioms Rotation.width_speed_col

end
end Landau.Sharp.TriMoment
