module
public import Sharp.Sill29Frame
public import Sharp.Sill29Modes
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Sill
variable {d : ℕ}

open LatticeFlow (Bounded Coeff Motion Expansion Regular poly)
variable {q : ℕ} {i j u : Fin q} {a b c t : ℝ}
open SingleAxis (join join_hot join_cold block block_hh block_hc block_ch block_cc)
open Recursion (Index pack)
open Flex (Mat)
variable {k : Fin (q+1)} {x : State q}
open Hinge (Coefs)

structure Ties (d : Data) (f : Frame) : Prop where
  S : d.S=f.S
  B : d.B=f.B
  u : d.B₁*f.s=f.u
  L : d.L=f.S*f.B
  L₁ : d.L₁*f.s=f.s*f.B+f.S*f.u
  H : f.N*d.H=f.B*f.b-f.S*f.m
  H₁ : f.n*d.H+f.N*f.s*d.H₁=f.u*f.b+f.B*f.l-f.s*f.m-f.S*f.h

structure Aligned (w v : Coefs) (f : Frame) : Prop where
  B : w .hot=f.B
  S : w .width=f.S
  u : v .hot=f.u
  s : v .width=f.s

variable {d : Data} {f : Frame} {w v : Coefs}

namespace Ties
variable (h : Ties d f) (a : ℝ) (x : State q) (i u : Fin q)
include h

theorem cross :
    f.side (gust d a x u) i =
      f.B*f.base 1 x i u-f.S*diag i u*f.top 1 x := by
  simp only [Frame.side,Frame.base,Frame.top,gust,gap,h.L]
  linear_combination diag i u * h.H

theorem variation :
    f.side₁ (gust d a x u) i =
      f.u*f.base 1 x i u-f.s*diag i u*f.top 1 x+
      (f.B*f.base₁ 1 x i u-f.S*diag i u*f.top₁ 1 x) := by
  simp only [Frame.side₁,Frame.base,Frame.top,Frame.base₁,Frame.top₁,gust,gap,slope,h.L]
  linear_combination diag i u * h.H₁ - f.N*(tr x.C*diag i u+x.C i u)*h.L₁

theorem hot : f.s*(gust d a x u).H = f.u*x.G u+f.B*f.s*x.J u := by
  simp only [gust,h.B]
  linear_combination x.G u*h.u

theorem section₁ :
    f.s*(wind d x).U i =
      -(q:ℝ)⁻¹*(f.S*f.B*f.s*x.U i+(f.s*f.B+f.S*f.u)*x.R i) := by
  simp only [wind,h.L]
  linear_combination -(q:ℝ)⁻¹*x.R i*h.L₁

theorem variation₀ :
    f.n*gap d x+f.N*f.s*slope d x =
    f.u*f.b+f.B*f.l-f.s*f.m-f.S*f.h
    - (f.n*f.S*f.B+f.N*(f.s*f.B+f.S*f.u))*tr x.C-f.N*f.s*f.S*f.B*tr x.D := by
  simp only [gap,slope,h.L]
  linear_combination h.H₁ - f.N*tr x.C*h.L₁

#print axioms variation
end Ties

end Sill
end
end Landau.Sharp
