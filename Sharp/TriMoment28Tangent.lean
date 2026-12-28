module
public import Sharp.TriMoment28Frame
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
open Arc (clock lost)
open Estimates (velocity)
variable {s z : ℝ} {Q : ℝ → ℝ} {N : ℕ}

theorem Grid.track_cont (g : Grid s z Q) (hn : 0 < N) (J : Scheme) (m : Mode)
    (w : State) (i : ℕ) (σ : Pattern i) :
    ContinuousAt (fun u => track J m w (Q u) N i σ) s := by
  induction i with
  | zero => exact continuousAt_const
  | succ i ih =>
    let W := fun u => track J m w (Q u) N i (fun j => σ j.succ)
    let B := fun u => (lost (Q u) N i,clock (Q u) N i,(1:ℝ),W u)
    have h₁ := HasDerivAt.continuousAt (g.gap hn i)
    have h₂ := HasDerivAt.continuousAt (g.node hn i)
    have h₃ := HasDerivAt.continuousAt (g.turn hn i (σ 0).2)
    have hb : ContinuousAt B s :=
      h₁.prodMk (h₂.prodMk (continuousAt_const.prodMk (ih _)))
    apply continuousAt_pi.mpr
    intro k
    have hr := J.regular m (σ 0).1 (B s) (lost_le g.domain hn i).2 k
    exact ((hr.base.comp hb).add (h₁.mul (hr.drift.comp hb))).add (h₃.mul (hr.noise.comp hb))

theorem Grid.dcol_cont (g : Grid s z Q) (hn : 0 < N)
    (σ : Pattern N) (i : ℕ) (j : Fin 3) :
    ContinuousAt (fun u => dcol (Q u) N σ i j) s := by
  have hh := continuousAt_pi.mp (g.track_cont hn rule .column (initial i) N σ)
  fin_cases j
  · exact hh 3
  · exact hh 4
  · exact hh 5

theorem Grid.dcov_cont (g : Grid s z Q) (hn : 0 < N)
    (σ : Pattern N) (i j : Fin 3) :
    ContinuousAt (fun u => dmat (terminal rule Cov.model (Q u) N σ) i j) s := by
  have hh := continuousAt_pi.mp
    (g.track_cont hn rule Cov.model.mode (initial Cov.model.seed) N σ)
  fin_cases i <;> fin_cases j
  · exact hh 0
  · exact hh 1
  · exact hh 2
  · exact hh 1
  · exact hh 3
  · exact hh 4
  · exact hh 2
  · exact hh 4
  · exact (hh 0).neg.sub (hh 3)

theorem velocity_cont : Continuous (fun u => velocity (root u)) := by
  have h := root_continuous
  unfold velocity
  fun_prop

theorem Grid.cov_cont (g : Grid s z Q) (hn : 0 < N)
    (σ : Pattern N) (i j : Fin 3) :
    ContinuousAt (fun u => covFlow (Q u) N σ i j) s := by
  have hq := HasDerivAt.continuousAt g.motion
  have hv : ContinuousAt (fun u => velocity (Q u)) s := by
    unfold velocity
    fun_prop
  exact (hv.mul (continuousAt_const (y:=(1:TriGauss.Mat) i j))).add (g.dcov_cont hn σ i j)

theorem smoothed_speed (hs : s ∈ Ioc (0:ℝ) (77/1521)) :
    ∀ᶠ u in 𝓝 s, Estimates.width (root u) = u ∧ 1/2 < root u ∧ root u < 1 := by
  have hr : ContinuousAt root s := root_continuous.continuousAt
  filter_upwards [width_near hs,
    hr.eventually (Ioo_mem_nhds (root_strict hs) (root_band hs).2)] with u h₁ h₂
  exact ⟨h₁,h₂⟩

end Rotation

#print axioms Rotation.Grid.track_cont
#print axioms Rotation.Grid.cov_cont

end
end Landau.Sharp.TriMoment
