module
public import Sharp.Delta29Positive
public import Sharp.Delta29Flow
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Delta
variable {d : ℕ}

open Facet (Datum exactData params)
open Dual.SplitHeat.BeamModel (beta)
open Sill (Frame)
variable {j v s t ξ : ℝ} {Z C : ℝ → ℝ}

open Dual.SplitHeat
open Landau.Dynamics Landau.Velocity.Walk
open Vista (damp clock)
open Arch (time cutoff rewind)
open Intrinsic (baseVar)
variable {l : ℝ}

open Rill (frame Y G R)

/-- Correspondence for a fixed physical frame. In both derivative
identities the total horizon and the initial eigenvalues are fixed. -/
structure Relations (f : Frame) (m : Datum ℝ) : Prop where
  width : f.S = m.s
  ds : f.s = m.B/m.u
  speed : f.B = 1/m.B
  du : f.u = -m.Bd/(m.B*m.u)
  normal : f.N = m.N/m.J
  dn : f.n = m.NJ/m.J^2*(m.B/m.u)
  mean : f.m = m.C/m.J
  dh : f.h = m.CJ/m.J^2*(m.B/m.u)
  tangent : f.l = 0
  u_pos : 0 < m.u
  B_pos : 0 < m.B
  J_pos : 0 < m.J
  C_pos : 0 < m.C
  two : m.two = 2
  center : m.a = 2/5

theorem cold_tangent (hd : 4 ≤ d) (ha : l ∈ Icc (0:ℝ) 1) (hξ : ξ ∈ Ioo (0:ℝ) 1) :
    (frame d l ξ 1).l = 0 := by
  have hh := Rill.cold_dot hd ha hξ (show (1:ℝ) ∈ Icc 0 1 from right_mem_Icc.mpr zero_le_one)
  exact hh.unique ((hasDerivAt_const ξ (1:ℝ)).congr_of_eventuallyEq (by
    filter_upwards [Ioo_mem_nhds hξ.1 hξ.2] with x hx
    exact Rill.normal hd ha hx))

theorem ClockData.connect (h : ClockData d Z C) (hd : 4 ≤ d) (hξ : ξ ∈ Ioo (0:ℝ) 1)
    (hl : l = (1+beta d)*v) (ha : l ∈ Ioc (0:ℝ) 1) (hs : ξ ≤ 1/10)
    (hz : DifferentiableAt ℝ Z (Intrinsic.width d ξ))
    (hc : DifferentiableAt ℝ C (Intrinsic.width d ξ)) :
    Relations (frame d l ξ 1) (actual d v Z C ξ) := by
  have ht := Ioc_subset_Icc_self ha
  refine ⟨rfl,?_,speed d ξ,?_,h.N_eq hd hξ hl ht,h.d_N hd hξ hl ht hz hc,
    h.m_eq hd hξ hl ht,h.d_m hd hξ hl ht hz hc,cold_tangent hd ht hξ,?_,
    B_pos hd ξ v Z C,h.J_pos hd hξ hl ht,h.C_pos hd hξ hl hs ha,rfl,rfl⟩
  · rw [B,h.u_eq hξ]
    exact d_width hd hξ
  · rw [d_speed hd hξ,B,h.u_eq hξ,Datum.Bd,neg_neg]
    rfl
  rw [h.u_eq hξ]
  exact sub_pos.mpr hξ.2

#print axioms ClockData.connect

end Delta
end
end Landau.Sharp
