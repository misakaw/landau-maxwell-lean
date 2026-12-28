module
public import Sharp.TangentTransfer28
public import Sharp.TangentFinite28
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
    {Z : Ω → Space q × ℝ} {u : ℕ → ℕ}

/-- Identify a joint law by comparing the conditional normal distribution
on each deterministic partition before taking the mesh to zero. -/
theorem kernel_limit (hq : 0 < q) (hc : 0 ≤ c) (z : Space q)
    (hy : Measurable Y) (hw : Measurable W) (hi : IndepFun Y W P)
    (hY : ∀ i, IsBrownianReal (fun t w => Y w i t) P)
    (hW : ∀ i, IsBrownianReal (fun t w => W w i t) P)
    (hw' : iIndepFun (fun i w => W w i) P)
    (hz : Measurable Z) (hu : Tendsto u atTop atTop)
    (hl : ∀ᵐ w ∂P, Tendsto (fun n => discrete c z (u n) Y W w) atTop (𝓝 (Z w))) :
    P.map Z = pathLaw P (fun i t w => Y w i t) (floorVar q c) z :=
  match_limits (X := fun n => discrete c z n Y W) (U := fun n => mixture c z n Y)
    (fun _ => discrete_meas hy hw _ _ _) (fun _ => mixture_meas hy _ _ _) hz
    ((rawEndpoint_meas hY).prodMk (pathSignal_meas hY _ _))
    (discrete_law hy hw hi hW hw' c z) (mixture_limit hq hc hY z) hu hl

theorem same_pathLaw {B R : Fin q → ℝ≥0 → Ω → ℝ}
    (hb : ∀ i, IsBrownianReal (B i) P)
    (hi : iIndepFun (fun i w t => B i t w) P)
    (hr : ∀ i, IsBrownianReal (R i) P)
    (hj : iIndepFun (fun i w t => R i t w) P)
    {m : ℝ≥0} (hm : m ≠ 0) (z : Space q) :
    pathLaw P B m z = pathLaw P R m z := by
  obtain ⟨ρ,hρ⟩ := spectral_existence q
  rw [path_joint_density hb hi hm hρ,path_joint_density hr hj hm hρ]

#print axioms kernel_limit

end Tangent

end
end Landau.Sharp
