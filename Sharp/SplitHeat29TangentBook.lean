module
public import Sharp.SplitHeat29TangentEndpoint
public import Sharp.SplitHeat29TangentSum
public import Sharp.TubeLower28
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

namespace Tangent
open Turn Two Landau.Velocity.Walk BeamModel
variable {i j k : Fin d} {T δ : ℝ} {G : Profile} {p : Space d}

theorem line_standard (hd : 2 ≤ d) (k : Fin d) : AxialData (Beams.pair k).start k := by
  rw [AxialData,axis_val hd,Tube.beam_zero,order]
  ring

theorem cap_positive (hd : 2 ≤ d) (ht : 0 < t) : 0 < Line.cap d t := by
  let k : Fin d := ⟨0,by omega⟩
  exact cap_pos hd (Beams.standard k) (line_standard hd k) ht

def account (d : ℕ) (T s : ℝ) :=
  hotP d T s*Fh d s+order d*coldP d T s*Fc d s

def correction (d : ℕ) (T δ s : ℝ) :=
  δ*(account d T s+(1/100/T^2)*s)

def book (d : ℕ) (T δ s : ℝ) :=
  path (trialHeat T) d (hotWeight T) (coldWeight T) T s+
  BeamModel.allowance d T s+correction d T δ s

theorem account_top (d : ℕ) (t : ℝ) :
    account d t t = hotWeight t*Fh d t+order d*coldWeight t*Fc d t := by
  rw [account,hotP,coldP,R,L,weight_top,weight_top]

theorem correction_top (d : ℕ) (ht : 0 < t) (δ : ℝ) :
    correction d t δ t = δ*(account d t t+1/100/t) := by
  rw [correction,show 1/100/t^2*t = 1/100/t by field_simp]

theorem book_initial (d : ℕ) (T δ : ℝ) :
    book d T δ 0 = δ*(order d*coldP d T 0*(1/4)) := by
  simp [book,path_zero,BeamModel.allowance,Leading.area,correction,account,Fh_zero,Fc]

def slopeBill (d : ℕ) (T s : ℝ) :=
  hotP d T s*(4*Fh d s+dFh d s-2*Fc d s)+
    order d*coldP d T s*(-2*beta d*Fh d s+2*Axial.n (order d)*Fc d s-2*Axial.n (order d))

theorem account' (hd : 2 ≤ d) (k : Fin d) (T s : ℝ) :
    HasDerivAt (account d T) (slopeBill d T s) s := by
  have hq := order_pos hd
  have h₁ := R' hd k (hotWeight T) (coldWeight T) T s
  have h₂ := L' hd (hotWeight T) (coldWeight T) T s
  apply ((h₁.mul (Fh' hd s)).add ((h₂.const_mul (order d)).mul (Fc' d s))).congr_deriv
  unfold slopeBill hotP coldP beta Axial.n
  field_simp
  ring

#print axioms cap_positive
#print axioms account'

end Tangent

end SplitHeat
end Dual
end
end Landau.Sharp
