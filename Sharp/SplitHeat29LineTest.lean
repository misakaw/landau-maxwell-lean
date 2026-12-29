module
public import Sharp.SplitHeat29LineEnd
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Dual
open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

namespace SplitHeat

namespace BeamModel
open Turn Two Landau.Velocity.Walk
variable {i j k : Fin d} {T : ℝ} {G : Profile} {p : Space d}

def expense (G : Profile) (d : ℕ) (w z T t : ℝ) :=
  net d t (Orbit.clock.u t) (Orbit.clock.c t) (R d w z T t) (L d w z T t)
    (G.axial t) (G.H t) (G.speed t) (G.D t)

/-- All conditions below concern scalar functions of time. The two limits
may be nonzero even though the corresponding variances vanish. -/
structure Trial (d : ℕ) (G : Profile) (T w z : ℝ) (C : ℝ → ℝ) : Prop where
  pure : G.κ = 0
  origin : G.axial 0 = 0
  initial : G.H 0 = 0
  axis : ∀ s ∈ Icc 0 T, HasDerivAt G.axial (G.speed s) s
  side : ∀ s ∈ Icc 0 T, HasDerivAt G.H (G.D s) s
  top : ∃ u, Tendsto (fun t => Line.top d t (Orbit.clock.u t) (G.axial t))
    (𝓝[>] (0:ℝ)) (𝓝 u)
  low : ∃ v, Tendsto (fun t => Line.low d t (Orbit.clock.u t) (G.H t))
    (𝓝[>] (0:ℝ)) (𝓝 v)
  weights : 0 < w ∧ 0 < z
  matchH : 1/w = 2*G.axial T
  matchC : 1/z = 2*G.H T
  start : 0 ≤ C 0
  cont : ContinuousOn C (Icc 0 T)
  rate : ∀ t ∈ Ioc 0 T, ∃ v, HasDerivAt C v t ∧ expense G d w z T t ≤ v
  cap : principal d T (Orbit.clock.u T) + C T ≤ (d:ℝ)+1

variable {w z : ℝ} {C : ℝ → ℝ}

theorem Trial.limit (h : Trial d G T w z C) (hd : 2 ≤ d) (k : Fin d) :
    Tendsto (path G d w z T) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  obtain ⟨a,ha⟩ := h.top
  obtain ⟨b,hb⟩ := h.low
  have hR := (R' hd k w z T 0).continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s:=Ioi 0))
  have hL := (L' hd w z T 0).continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s:=Ioi 0))
  have hx := ((Orbit.clock_valid 0).derivative 0 ⟨le_rfl,le_rfl⟩).continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s:=Ioi 0))
  have hc := (cap' hd 0).continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s:=Ioi 0))
  have he := (E' hd 0).continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s:=Ioi 0))
  have hv := (base' d 0).continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s:=Ioi 0))
  have h₁ := hR.mul (((ha.pow 2).mul hc).add (((hx.pow 2).const_mul 4).mul hv))
  have h₂ := (hL.const_mul (order d)).mul ((hb.pow 2).mul he)
  have h₃ := h₁.add h₂
  have h0 : Line.cap d 0 = 0 := by
    simp [Line.cap,Axial.cap,Axial.u,Axial.r,Axial.timeX,thermalFactor];ring
  have hE : E d 0 = 0 := by simp [E,thermalFactor]
  simpa only [h0,hE,(Orbit.clock_valid T).initial,zero_pow (by decide : 2 ≠ 0),mul_zero,
    zero_mul,add_zero] using! h₃

#print axioms Trial.limit

end BeamModel

end SplitHeat
end Dual
end
end Landau.Sharp
