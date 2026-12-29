module
public import Sharp.Vane29BV
public import Sharp.Chime29Endpoint
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Vane
variable {d : ℕ}

open Glide Chime
open Landau.Sharp.Dual Landau.Velocity.Atom Landau.Angular
variable {P : Packet d} {R : ℕ → Packet d} {μ : Measure (Space d)}
  {g q z : Space d → ℝ} {k : Fin d} {n : ℕ} {L B c M A : ℝ}

def Caps (R : ℕ → Packet d) (k : Fin d) (c L : ℝ) :=
  ∃ B, ∀ᶠ i in atTop, Control (R i) k c L B

theorem Caps.basic (h : Caps R k c L) :
    ∀ᶠ i in atTop, IsProbabilityMeasure (R i).prob ∧ Moments (R i).prob := by
  obtain ⟨B,hb⟩ := h
  filter_upwards [hb] with i hi
  obtain ⟨u,hu⟩ := hi.some_bound
  exact ⟨prob hu,moments hu⟩

theorem Caps.test (h : Caps R k c L) (hz : Continuous z) (h₄ : Fourth R z)
    (hw : Tendsto (fun n => (R n).signed z) atTop (𝓝 A)) :
    Test (fun n => (R n).density) (fun n => (R n).score k)
      (fun n => (R n).cost k) L z A := by
  obtain ⟨B,hb⟩ := h
  obtain ⟨M,hM⟩ := h₄
  refine ⟨_,M,hw,?_⟩
  filter_upwards [hb,hM] with n hn hm
  obtain ⟨u,hu⟩ := hn.some_bound
  have he := hu.fourth (z:=z) hm.1 hm.2
  exact ⟨hu.meas k hz,he,fun _ => hu.error hz he⟩

theorem Caps.fourth (h : Caps R k c L) (ho : Converges (fun n => (R n).prob) μ)
    (hf : Poly n z) : Fourth R z := by
  let M := ∫ x, (z x)^4 ∂μ
  refine ⟨M+1,?_⟩
  filter_upwards [h.basic,(ho (hf.pow 4)).eventually
    (gt_mem_nhds (show M < M+1 by linarith))] with i hi hq
  exact ⟨hi.2 (hf.pow 4),hq.le⟩

theorem Caps.second (h : Caps R k c L) (ho : Converges (fun n => (R n).prob) μ) :
    ∃ M, Second R M := by
  let M := ∫ x, Walk.weight x ∂μ
  refine ⟨M+1,?_⟩
  filter_upwards [h.basic,(ho weight_poly).eventually
    (gt_mem_nhds (show M < M+1 by linarith))] with i hi hq
  exact ⟨hi.2 weight_poly,hq.le⟩

theorem Caps.strong [IsProbabilityMeasure μ] (h : Caps R k c L) (hd : 2 ≤ d)
    (hc : 0 ≤ c) (ho : Converges (fun n => (R n).prob) μ)
    (hw : Weak R μ) (he : μ = densityMeasure g) (hs : Smooth k g q) :
    Strong k (fun n => (R n).density) (fun n => (R n).score k) g q c (3*c^2) := by
  obtain ⟨M,hm⟩ := h.second ho
  obtain ⟨B,hb⟩ := h
  refine ⟨hc,hs,hb.mono fun _ hn => hn.regular,?_⟩
  exact from_weak (C:=1+B) hd ⟨hs.int,hs.nonneg⟩ he hw
    (hb.mono fun _ hn => ⟨rfl,hn.bv⟩) hm

#print axioms Caps.test
#print axioms Caps.strong

end Vane
end
end Landau.Sharp
