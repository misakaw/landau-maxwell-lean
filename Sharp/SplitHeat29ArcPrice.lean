module
public import Sharp.SplitHeat29ArcGap
public import Sharp.SplitHeat29ArcClocks
public import Sharp.ChordModes
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)}

namespace Dual
open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

namespace SplitHeat

namespace Arc
open Turn Two Landau.Velocity.Walk BeamModel Rectangle
variable {t s j c g a h z u k L : ℝ}
open Chord
variable {δ : ℝ}

def offer (d : ℕ) (δ t : ℝ) :=
  price (scale t) (beta d) (1-δ) (driftWidth d t) (angularWidth d t)

theorem estimated (hd : 2 ≤ d) (ht : 0 < t) (hm : MinDiffusion μ δ) (i : Fin d) :
    chordInfo μ δ ((d:ℝ)/order d) t i ≤ offer d δ t := by
  obtain ⟨hl,hr⟩ := denom hd ht ⟨hm.1,hm.2.1⟩
  have hh := mul_le_mul_of_nonneg_left (hm.2.2 i) (angular_nonneg hd ht.le)
  rw [chordInfo,low,high hd,offer,price,Chord.meanWidth,Chord.offset]
  apply div_le_div_of_nonneg_right _ (mul_pos hl hr).le
  linarith only [hh]

theorem info_bound (hv : MomentFlow ν) (ht : 0 < t) (n : ℕ)
    (hr : Regular (flowLog ν (regR n) (regS n) t))
    (hm : MinDiffusion (ν 0) δ) (i : Fin d) :
    info (flowLog ν (regR n) (regS n) t) i ≤ offer d δ t := by
  have hd := hv.dim
  let : NeZero d := ⟨by omega⟩
  have : IsProbabilityMeasure (ν t) := (hv.normal t ht.le).prob
  have hreg := regularPath_flow hv n
  let ρ := regularPath ν n 0
  have hs : Standard ρ := hreg.normal 0 le_rfl
  have hδ := regular_min hv n hm
  obtain ⟨hlo,hhi,hmax⟩ := chord_top hd hs hδ
  have hcap := chord_measure_test hreg (μ:=ρ) rfl hδ hlo hhi hmax ht
  have : IsProbabilityMeasure (law (flowLog ν (regR n) (regS n) t)) :=
    prob_logMix (μ := ν t) (r := regR n) (s := regS n) (rescaling_reg n).2.1
  have hp : Prepared (flowLog ν (regR n) (regS n) t) :=
    ⟨hr.smooth,hr.velocity,hr.score,hr.hess,hr.spin,hr.grad⟩
  have heq : law (flowLog ν (regR n) (regS n) t) = regularPath ν n t := by
    change law (logMix (ν t) (regR n) (regS n)) =
      densityMeasure (mix (ν t) (regR n) (regS n))
    exact (hv.normal t ht.le).measure_mix (regR n) (rescaling_reg n).2.1 |>.symm
  refine le_trans ?_ (estimated hd ht hδ i)
  exact compact_score_test_bound hp i _ (fun φ hφ hc => by rw [heq];exact hcap i φ hφ hc)

#print axioms info_bound

end Arc

end SplitHeat
end Dual
end
end Landau.Sharp
