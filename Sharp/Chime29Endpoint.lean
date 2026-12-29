module
public import Sharp.Chime29Pass
public import Sharp.Chime29Moment
public import Sharp.Glide29Observed
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Chime
variable {d : ℕ}

open HighLaw28 (phase)
variable {μ : Measure (Space d)} {ρ : ℕ → Measure (Space d)} {n m : ℕ} {k : Space d}
open Landau.Sharp.Dual
open Glide Flex
variable {L c : ℝ} {B : Packet d} {R : ℕ → Packet d} {f : Space d → ℝ}
open Dual.SplitHeat Landau.Velocity.Atom Landau.Angular
variable {W : Hot.Form d} {a : ℝ}

/-- All convergence requirements are on polynomial test functions.
The uniform precision and motion bounds are for one fixed label. -/
structure Endpoint (R : ℕ → Packet d) (μ : Measure (Space d))
    (W : Hot.Form d) (a : ℝ) : Prop where
  caps : ∃ c L, 0 ≤ c ∧ 0 ≤ L ∧ ∀ᶠ n in atTop, (R n).Bounded c L
  ordinary : Converges (fun n => (R n).prob) μ
  signed : ∀ ⦃n z⦄, Poly n z → Tendsto (fun m => (R m).signed z) atTop (𝓝 (a*W z))

theorem Endpoint.fourth (h : Endpoint R μ W a) (hf : Poly n f) : Fourth R f := by
  obtain ⟨_,_,_,_,hc⟩ := h.caps
  let M := ∫ x, (f x)^4 ∂μ
  refine ⟨M+1,?_⟩
  filter_upwards [hc,(h.ordinary (hf.pow 4)).eventually
    (gt_mem_nhds (show M < M+1 by linarith))] with i hi hq
  exact ⟨moments hi (hf.pow 4),hq.le⟩

theorem Endpoint.second (h : Endpoint R μ W a) : ∃ M, Second R M := by
  obtain ⟨_,_,_,_,hc⟩ := h.caps
  let M := ∫ x, Walk.weight x ∂μ
  refine ⟨M+1,?_⟩
  filter_upwards [hc,(h.ordinary weight_poly).eventually
    (gt_mem_nhds (show M < M+1 by linarith))] with i hi hq
  exact ⟨moments hi weight_poly,hq.le⟩

theorem Endpoint.weak [IsProbabilityMeasure μ] (h : Endpoint R μ W a) (ht : Tails μ) :
    Glide.Weak R μ := by
  obtain ⟨_,_,_,_,hc⟩ := h.caps
  exact h.ordinary.weak ht (hc.mono fun _ hi => ⟨prob hi,moments hi⟩)

theorem Endpoint.cost [IsProbabilityMeasure (law f)] (h : Endpoint R (law f) W a)
    (hd : 2 ≤ d) (ht : Tails (law f)) (hh : Detect (law f))
    (hu : ContDiff ℝ ∞ f) (hW : Hot.Represented W (law f))
    (hp : ∀ i, MemLp (X i f) 2 (law f)) (j : Fin d) :
    Tendsto (fun m => (R m).cost j) atTop (𝓝 (a*W (D j f))) := by
  obtain ⟨c,L,hc,hl,hb⟩ := h.caps
  obtain ⟨M,hm⟩ := h.second
  exact weak_poly hd hc hl hb hm (h.weak ht) ht hh hu hW hp
    (fun hz => h.fourth hz) j a (fun hz => h.signed hz)

#print axioms Endpoint.cost

end Chime
end
end Landau.Sharp
