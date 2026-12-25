module
public import Sharp.CoordinateSource
public import Landau.SourceContinuity

@[expose] public section
namespace Landau.Velocity
open MeasureTheory Set Filter Topology Angular
open scoped ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {d : ℕ} {A : Set ℝ} {U : Path d} {M : ℝ → Fin d → ℝ}

namespace Joint

theorem coordinate_energy_cont (h : Joint A U)
    (_hm : ∀ j, ContinuousOn (fun t => M t j) A) (i : Fin d) :
    ContinuousOn (fun z : ℝ × Space d => coordinateEnergy (U z.1) i z.2)
      (A ×ˢ univ) := by
  have hp := h.partialD i
  exact (h.exp.mul hp.sq).cont

theorem coordinate_rate_cont (h : Joint A U)
    (hm : ∀ j, ContinuousOn (fun t => M t j) A) (i : Fin d) :
    ContinuousOn
      (fun z : ℝ × Space d => coordinateRate (U z.1)
        (logRate (fieldWeights M z.1) (U z.1)) i z.2) (A ×ˢ univ) := by
  have hp := h.partialD i
  have hr := h.logRate_cont (fieldWeights_cont hm)
  convert (h.exp.mul ((hr.mul hp.sq).add ((hp.mul (hr.partialD i)).scale 2))).cont
      using 1
  ext z
  simp [coordinateRate]
  ring

theorem coordinate_source_cont (h : Joint A U)
    (hm : ∀ j, ContinuousOn (fun t => M t j) A) (i : Fin d) :
    ContinuousOn
      (fun z : ℝ × Space d => -Real.exp (U z.1 z.2) *
        coordinateLocalSource (fieldWeights M z.1) (U z.1)
          (logRate (fieldWeights M z.1) (U z.1)) i z.2) (A ×ˢ univ) := by
  have hp := h.partialD i
  have hw := fieldWeights_cont hm
  have hr := h.logRate_cont hw
  have hs0 : Joint A (fun t x =>
      2 * carré (fieldWeights M t) (U t) (fun y => (D i (U t) y)^2) x +
      laplace (fieldWeights M t) (fun y => (D i (U t) y)^2) x +
      euler (fun y => (D i (U t) y)^2) x -
      2 * (D i (U t) x * D i (logRate (fieldWeights M t) (U t)) x)) := by
    exact (((((h.carre_cont hp.sq hw).scale 2).add
      (hp.sq.laplace_cont hw)).add (hp.sq.euler_cont)).sub
      ((hp.mul (hr.partialD i)).scale 2))
  have hs : Joint A (fun t => coordinateLocalSource (fieldWeights M t) (U t)
      (logRate (fieldWeights M t) (U t)) i) := by
    apply hs0.congr
    intro t ht x
    unfold coordinateLocalSource
    ring
  convert ((h.exp.mul hs).scale (-1)).cont using 1
  ext z
  ring

end Joint
end
end Landau.Velocity
