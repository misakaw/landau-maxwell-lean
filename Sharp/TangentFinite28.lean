module
public import Sharp.TangentPathMeas28
public import Sharp.TangentKernel28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Tangent

open ProbabilityTheory Landau.Velocity.Atom
open scoped NNReal

variable {q : ℕ} {j : Fin (q+1)} {v x : Space (q+1)} {c θ : ℝ}


variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → Traces (Fin q)} {W : Ω → Traces (Option (Fin q))}

def discrete (c : ℝ) (z : Space q) (n : ℕ) (Y : Ω → Traces (Fin q))
    (W : Ω → Traces (Option (Fin q))) (w : Ω) :=
  (endpoint (Y w),functional c z n (Y w) (W w))

def mixture (c : ℝ) (z : Space q) (n : ℕ) (Y : Ω → Traces (Fin q)) (p : Ω × ℝ) :=
  (endpoint (Y p.1),normalSignal c z n (Y p.1,p.2))

theorem discrete_meas (hy : Measurable Y) (hw : Measurable W)
    (c : ℝ) (z : Space q) (n : ℕ) :
    Measurable (discrete c z n Y W) :=
  ((endpoint_meas q).comp hy).prodMk ((functional_meas c z n).comp (hy.prodMk hw))

theorem mixture_meas (hy : Measurable Y) (c : ℝ) (z : Space q) (n : ℕ) :
    Measurable (mixture c z n Y) :=
  ((endpoint_meas q).comp (hy.comp measurable_fst)).prodMk
    ((normalSignal_meas c z n).comp ((hy.comp measurable_fst).prodMk measurable_snd))

/-- For every finite grid the conditional innovation is a single
independent standard normal multiplied by the realized standard deviation. -/
theorem discrete_law (hy : Measurable Y) (hw : Measurable W)
    (hi : IndepFun Y W P)
    (h : ∀ i, IsBrownianReal (fun t w => W w i t) P)
    (hw' : iIndepFun (fun i w => W w i) P)
    (c : ℝ) (z : Space q) (n : ℕ) :
    P.map (discrete c z n Y W) = (P.prod (gaussianReal 0 1)).map (mixture c z n Y) :=
  independent_output (endpoint_meas q) hy hw hi (functional_meas c z n)
    (normalSignal_meas c z n) (fun y => weighted_map h hw' n (coeffs c z n y))

omit [IsProbabilityMeasure P] in
theorem mixture_limit (hq : 0 < q) (hc : 0 ≤ c)
    (hY : ∀ i, IsBrownianReal (fun t w => Y w i t) P)
    (z : Space q) :
    ∀ᵐ p ∂P.prod (gaussianReal 0 1), Tendsto (fun n => mixture c z n Y p) atTop
      (𝓝 (rawEndpoint (fun i t w => Y w i t) p,
        pathSignal (fun i t w => Y w i t) (floorVar q c) z p)) := by
  have h : ∀ᵐ w ∂P, ∀ i, Continuous (Y w i) := ae_all_iff.mpr fun i => (hY i).cont
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h] with p hp
  exact tendsto_const_nhds.prodMk_nhds ((variance_limit hq hc z hp).sqrt.const_mul p.2)

#print axioms discrete_law

end Tangent

end
end Landau.Sharp
