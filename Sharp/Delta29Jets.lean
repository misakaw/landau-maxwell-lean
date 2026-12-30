module
public import Sharp.Facet29Datum
public import Sharp.Rill29Frame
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

/-- The derivatives in this record are taken in the intrinsic
variable. The original velocity score differentiates in ξ. -/
def data (j v : ℝ) (Z C : ℝ → ℝ) (s : ℝ) :=
  exactData j s v (Z s) (deriv Z s) (C s) (deriv C s)

structure Jets (f : ℝ → Datum ℝ) (s : ℝ) : Prop where
  cold : HasDerivAt (fun t => (f t).J) (f s).Jd s
  main : HasDerivAt (fun t => (f t).C) (f s).Cd s
  den : HasDerivAt (fun t => (f t).N) (f s).Nd s

theorem jets (j v : ℝ) (hz : DifferentiableAt ℝ Z s) (hc : DifferentiableAt ℝ C s) :
    Jets (data j v Z C) s := by
  let f := data j v Z C
  let m := f s
  have h := hasDerivAt_id' s
  have hZ := hz.hasDerivAt
  have hC := hc.hasDerivAt
  have hU : HasDerivAt (fun t => (f t).u) m.ud s := by
    convert (h.mul hZ).const_sub 1 using 1
    · rfl
    change -Z s-s*deriv Z s = _
    ring
  have hB : HasDerivAt (fun t => (f t).B) m.Bd s := by
    simpa only [mul_one] using! (h.const_mul (1-j)).const_sub 1
  have hR : HasDerivAt (fun t => (f t).R) m.Rd s := by
    convert hZ.sub (((h.const_mul (1+j)).mul hC)) using 1
    · rfl
    change deriv Z s-(1+j)*(C s+s*deriv C s) = _
    ring
  have hK : HasDerivAt (fun t => (f t).C) m.Cd s := by
    convert hC.add ((hZ.const_mul v).mul hR) using 1
    · rfl
    change deriv C s+v*(deriv Z s*m.R+Z s*m.Rd) = _
    change _ = deriv C s+(v*deriv Z s*m.R+v*Z s*m.Rd)
    ring
  have hA : HasDerivAt (fun t => (f t).A) m.Ad s := by
    convert hZ.sub ((h.const_mul j).mul hK) using 1
    · rfl
    change deriv Z s-j*(m.C+s*m.Cd) = deriv Z s-(j*1*m.C+j*s*m.Cd)
    ring
  have hF : HasDerivAt (fun t => (f t).F) ((1+j)*v*m.ud) s := by
    convert (((h.const_mul ((1+j)*v)).mul hZ)).const_sub 1 using 1
    · rfl
    change (1+j)*v*(-Z s-s*deriv Z s) = _
    ring
  refine ⟨hA.mul hB,hK,?_⟩
  convert (hF.mul hU).mul hU using 1
  · rfl
  change (1+j)*v*m.ud*m.u*m.u+m.F*2*m.u*m.ud =
    ((1+j)*v*m.ud*m.u+m.F*m.ud)*m.u+m.F*m.u*m.ud
  ring

#print axioms jets

end Delta
end
end Landau.Sharp
