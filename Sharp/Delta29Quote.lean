module
public import Sharp.Delta29Relations
public import Sharp.Ledger29Quote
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

/-- Compare all thirteen signed coefficients before applying the
moment estimates. Each denominator is cleared using its own positivity
proof from the physical endpoint. -/
theorem Relations.quote {f : Frame} {m : Datum ℝ} (h : Relations f m) :
    Ledger.quoteAt f = params m := by
  have hu := h.u_pos
  have hB := h.B_pos
  have hJ := h.J_pos
  have hC := h.C_pos
  funext i
  fin_cases i
  · change 1/f.m =
      (m.B * m.J) / (m.B * m.C)
    rw [h.mean]
    field_simp
  · change -(f.S*f.N/f.m) =
      (-(m.B * m.s * m.N)) / (m.B * m.C)
    rw [h.width,h.normal,h.mean]
    field_simp
  · change -(f.N/f.m) =
      (-(m.B * m.N)) / (m.B * m.C)
    rw [h.normal,h.mean]
    field_simp
  · change f.N*f.B/f.m =
      (m.N) / (m.B * m.C)
    rw [h.normal,h.speed,h.mean]
    field_simp
  · change f.h-2*(2/5)*f.m =
      (m.B * m.B * m.CJ - m.two * m.a * m.C * m.u * m.B * m.J) / (m.u * m.B * m.J * m.J)
    rw [h.dh,h.mean,h.two,h.center]
    field_simp
  · change f.u*f.N+f.B*f.n-2*(2/5)*f.B*f.N =
      (m.NBJ - m.two * m.a * m.N * m.u * m.J) / (m.u * m.B * m.J * m.J)
    rw [h.du,h.normal,h.speed,h.dn,h.two,h.center,Datum.NBJ,Datum.NJ]
    field_simp
    ring
  · change f.B*f.N*f.s =
      (m.N * m.B * m.J) / (m.u * m.B * m.J * m.J)
    rw [h.speed,h.normal,h.ds]
    field_simp
  · change f.n-(2/5)*f.N =
      (m.B * m.B * m.NJ - m.a * m.N * m.u * m.B * m.J) / (m.u * m.B * m.J * m.J)
    rw [h.dn,h.normal,h.center]
    field_simp
  · change f.N*f.s =
      (m.N * m.B * m.B * m.J) / (m.u * m.B * m.J * m.J)
    rw [h.normal,h.ds]
    field_simp
  · change -(f.s*f.N+f.S*f.n) =
      (-(m.B * m.B * (m.N * m.J + m.s * m.NJ))) / (m.u * m.B * m.J * m.J)
    rw [h.ds,h.normal,h.width,h.dn]
    field_simp
  · change -(f.S*f.N*f.s) =
      (-(m.s * m.N * m.B * m.B * m.J)) / (m.u * m.B * m.J * m.J)
    rw [h.width,h.normal,h.ds]
    field_simp
  · change f.s =
      (m.B) / (m.u)
    exact h.ds
  · change -(2/5) =
      (-(m.a * m.u)) / (m.u)
    rw [h.center]
    field_simp

#print axioms Relations.quote

end Delta
end
end Landau.Sharp
