module
public import Sharp.Poly28Operator
public import Sharp.TestProjection
public import Mathlib.Analysis.InnerProductSpace.PiL2
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Dual

open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

variable {n m l : ℕ} {f g : Space d → ℝ} {i j : Fin d}

open scoped RealInnerProductSpace

theorem Poly.channel (c : Channel d) (hf : Poly n f) : Poly n (X c f) := by
  rcases c with i|⟨i,j⟩
  · exact hf.dx i
  · exact hf.spin i j

structure Tails (μ : Measure (Space d)) : Prop where
  poly : ∀ {n} {f : Space d → ℝ}, Poly n f → Integrable f μ
  exp : ∀ a : ℝ, Integrable (fun v => Real.exp (a * ‖v‖)) μ

theorem Tails.lp (h : Tails μ) (hf : Poly n f) : MemLp f 2 μ :=
  (memLp_two_iff_integrable_sq hf.smooth.continuous.aestronglyMeasurable).mpr
    (h.poly (hf.pow 2))

abbrev Bundle (μ : Measure (Space d)) := PiLp 2 (fun _ : Channel d => Lp ℝ 2 μ)

def strip (hf : ∀ c : Channel d, MemLp (X c f) 2 μ) : Bundle μ :=
  WithLp.toLp 2 fun c => (hf c).toLp _

def span (μ : Measure (Space d)) : Submodule ℝ (Bundle μ) where
  carrier := {U | ∃ (n : ℕ) (f : Space d → ℝ), Poly n f ∧ ∀ c, ⇑(U c) =ᵐ[μ] X c f}
  zero_mem' := by
    refine ⟨0,fun _ => 0,.const _ _,fun c => ?_⟩
    change ⇑(0 : Lp ℝ 2 μ) =ᵐ[μ] _
    rw [show X c (fun _ => (0:ℝ)) = (0 : Space d → ℝ) from funext (X_const c 0)]
    exact Lp.coeFn_zero _ _ _
  add_mem' := by
    rintro v w ⟨n,f,hf,hv⟩ ⟨m,g,hg,hw⟩
    refine ⟨max n m,_,(hf.mono (le_max_left _ _)).add (hg.mono (le_max_right _ _)),fun c => ?_⟩
    change ⇑(v c + w c) =ᵐ[μ] _
    filter_upwards [Lp.coeFn_add (v c) (w c),hv c,hw c] with x ha hb hc
    rw [ha,Pi.add_apply,hb,hc,X_add c hf.smooth hg.smooth]
  smul_mem' := by
    rintro a v ⟨n,f,hf,hv⟩
    refine ⟨n,_,hf.smul a,fun c => ?_⟩
    change ⇑(a • v c) =ᵐ[μ] _
    filter_upwards [Lp.coeFn_smul a (v c),hv c] with x ha hb
    rw [ha,Pi.smul_apply,hb,X_scale c a hf.smooth]
    rfl

theorem Tails.grad_mem (h : Tails μ) (hf : Poly n f) :
    strip (fun c => h.lp (hf.channel c)) ∈ span μ :=
  ⟨_,_,hf,fun c => (h.lp (hf.channel c)).coeFn_toLp⟩

def pair (U : Bundle μ) (f : Scalar d) :=
  ∑ c : Channel d, ∫ x, X c f x * U c x ∂μ

theorem inner_strip (U : Bundle μ) (hf : ∀ c : Channel d, MemLp (X c f) 2 μ) :
    ⟪strip hf,U⟫ = pair U f := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  refine (lp_mean _ _).value.symm.trans (integral_congr_ae ?_)
  filter_upwards [(hf c).coeFn_toLp] with x hx
  exact congrArg (· * U c x) hx

#print axioms Tails.grad_mem
#print axioms inner_strip

end Dual

end
end Landau.Sharp
