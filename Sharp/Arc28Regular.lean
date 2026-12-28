module
public import Sharp.Arc28Smooth
public import Sharp.Arc28Matching
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Arc

open Landau.Dynamics Landau.Velocity.Atom

variable {p q x y l u v z c : ℝ}


open AngleMix

structure TensorSmooth (x : ℝ) (F : ℝ → Sym) : Prop where
  a : ContDiffAt ℝ ∞ (fun r => (F r).a) x
  b : ContDiffAt ℝ ∞ (fun r => (F r).b) x
  c : ContDiffAt ℝ ∞ (fun r => (F r).c) x

variable {F : ℝ → Sym} {W : ℝ → State}

theorem TensorSmooth.det (h : TensorSmooth x F) :
    ContDiffAt ℝ ∞ (fun r => (F r).det) x :=
  (h.a.mul h.c).sub (h.b.pow 2)

theorem TensorSmooth.eventually_pos (h : TensorSmooth x F) (hp : (F x).Pos) :
    ∀ᶠ r in 𝓝 x, (F r).Pos :=
  (h.a.continuousAt.eventually (lt_mem_nhds hp.1)).and
    (h.det.continuousAt.eventually (lt_mem_nhds hp.2))

theorem smooth_shape (hx : 0 < x) (hw : ∀ k, ContDiffAt ℝ ∞ (fun r => W r k) x)
    (a y : ℝ) : TensorSmooth x (fun r => shape a r y (W r)) := by
  have hh := (Real.sqrt_pos.mpr hx).ne'
  constructor <;>
    simp only [shape,Sym.stretch,axialFactor,sideFactor,spread,mat] <;>
    fun_prop (disch := first | exact hx.ne' | assumption | norm_num)

theorem smooth_crosswise (hx : 0 < x) (hw : ∀ k, ContDiffAt ℝ ∞ (fun r => W r k) x) (a : ℝ) :
    ContDiffAt ℝ ∞ (fun r => crosswise a r (W r)) x := by
  have hh := (Real.sqrt_pos.mpr hx).ne'
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i <;> simp [crosswise,offset,axialFactor,sideFactor] <;>
    fun_prop (disch := first | exact hx.ne' | assumption | norm_num)

theorem smooth_lengthwise (hx : 0 < x) (hw : ∀ k, ContDiffAt ℝ ∞ (fun r => W r k) x) (a : ℝ) :
    ContDiffAt ℝ ∞ (fun r => lengthwise a r (W r)) x := by
  have hh := (Real.sqrt_pos.mpr hx).ne'
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i <;> simp [lengthwise,offset,axialFactor,sideFactor] <;>
    fun_prop (disch := first | exact hx.ne' | assumption | norm_num)

theorem smooth_mean (hx : 0 < x) (hw : ∀ k, ContDiffAt ℝ ∞ (fun r => W r k) x) (a l u : ℝ) :
    ContDiffAt ℝ ∞ (fun r => meanAt a r l u (W r)) x :=
  ((smooth_lengthwise hx hw a).const_smul l).add ((smooth_crosswise hx hw a).const_smul u)

#print axioms TensorSmooth.eventually_pos
#print axioms smooth_mean
#print axioms smooth_shape

end Arc

end
end Landau.Sharp
