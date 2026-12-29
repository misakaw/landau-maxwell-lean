module
public import Sharp.March29Scheme
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace March
variable {d : ℕ}

open Landau.Sharp.Dual Dual.SplitHeat Landau.Dynamics Landau.Velocity.Atom Landau.Angular
variable {n : ℕ} {T t : ℝ} {ν : Curve d} {M : ℝ → Space d}
    {W : ℝ → Hot.Form d} {z : Space d} {k : Fin d}
    {f g : Space d → ℝ}
variable {r : ℕ → Grid T} {U V : ℕ → ℕ → Readout d}

namespace Scheme

variable (h : Scheme r M k z U V) (hr : Fine r) (hs : Start (ν 0) U V)
    (hν : Law M ν) (hW : Hot.Equation W M ν k (fun _ => z) 0 T)
    (hM : ∀ i, ContinuousOn (fun u => M u i) (Icc 0 T)) (hT : 0 ≤ T)
include h hr hs hν hW hM hT

theorem pair (p : Test d n) :
    Tendsto (fun m => (U m (r m).size).eval p.1.val+(V m (r m).size).eval p.2.val)
      atTop (𝓝 ((∫ x, p.1.val x ∂ν T) + 2*W T p.2.val)) := by
  have hh := Weak.limit_basis (Module.finBasis ℝ (Test d n)) (h.joint n) hr
    (coupled_regular hM k z n) (target_cont hν hW) (target_deriv hν hW)
    (hs.joint hν hW n) p
  rw [target_value _ hT] at hh
  exact hh

theorem moments (hf : Poly n f) :
    Tendsto (fun m => (U m (r m).size).eval f) atTop (𝓝 (∫ x, f x ∂ν T)) ∧
      Tendsto (fun m => (V m (r m).size).eval f) atTop (𝓝 (2*W T f)) := by
  let p : Trial d n := ⟨f,hf⟩
  constructor
  · have hu := h.pair hr hs hν hW hM hT (p,0)
    change Tendsto (fun m => (U m (r m).size).eval f+(V m (r m).size).eval (fun _ => 0))
      atTop (𝓝 ((∫ x, f x ∂ν T) + 2*W T 0)) at hu
    simpa only [Readout.zero,map_zero,mul_zero,add_zero] using hu
  · have hv := h.pair hr hs hν hW hM hT (0,p)
    change Tendsto (fun m => (U m (r m).size).eval (fun _ => 0)+(V m (r m).size).eval f)
      atTop (𝓝 ((∫ _ : Space d, (0:ℝ) ∂ν T) + 2*W T f)) at hv
    simpa only [Readout.zero,integral_zero,zero_add] using hv

end Scheme

#print axioms Scheme.moments

end March
end
end Landau.Sharp
