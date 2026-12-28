module
public import Sharp.Boost28Total
public import Sharp.Boost28Bound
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

namespace Prompt.Boost
open Delta
variable {μ₀ : Measure (Space 3)} {k i j : Fin 3} {T x δ : ℝ}

open Landau.Velocity.Walk

variable {W U : ℝ} {ι : Type} [Fintype ι] {C : Cloud ι 3} {ξ : Curve 3}

def payable (μ₀ : Measure (Space 3)) (k : Fin 3) (t W U : ℝ) :=
  let x := Axial.timeX t
  let δ := diffusivity μ₀ k
  Delta.price μ₀ k t x (heat x δ) 0 (weights k W U)
    (invoice μ₀ k t (PH x δ) (PC x δ)) 0
    (chordInfo μ₀ δ (((3:ℕ):ℝ)/order 3) t)

theorem terminal_weights (h : Zone x δ) (k i : Fin 3) :
    0 ≤ 1/weights k (WH x δ) (WC x δ) i-2*heat x δ+(0 : Space 3) i := by
  have hx := h.pos
  by_cases hi : i=k
  · simp [weights,axis,hi,WH]
  simp [weights,axis,hi,WC]
  positivity

theorem upper (hv : MomentFlow ξ) (he : ξ 0 = C.start) (ht : 0 < t)
    (hk : ∀ i, Velocity.diagonal C.start i ≤ Velocity.diagonal C.start k)
    (hm : MinDiffusion C.start (diffusivity C.start k))
    (hz : Zone (Axial.timeX t) (diffusivity C.start k))
    (hx : Axial.timeX t ≤ 1/16) (hc : ∀ s ∈ Ioc 0 t, TaxBound C.start k s) :
    let x := Axial.timeX t
    let δ := diffusivity C.start k
    2*x*dissipationAt ξ t ≤ payable C.start k t (WH x δ) (WC x δ) := by
  let x := Axial.timeX t
  let δ := diffusivity C.start k
  let A := 1/WH x δ
  let B := 1/WC x δ
  have ha : 0 < A := one_div_pos.mpr (weights_pos hz).1
  have hb : 0 < B := one_div_pos.mpr (weights_pos hz).2
  have hn : Standard C.start := he ▸ hv.normal 0 le_rfl
  have hp := Early.axis_pos k ha hb
  have hr := Clock.valid_basic t
  have hg := gauge_ok δ t C.start k (axis k A B)
  have hd (s : ℝ) (hs : s ∈ Ioc 0 t) :
      ∃ r, HasDerivAt (total k δ A B t) r s ∧
        (gauge δ).due (Clock.basic.scheme C.start k (axis k A B) t)
          C.start k (axis k A B) t s ≤ r :=
    ⟨_,total_deriv k δ A B t s,due hn ha hb hk hz hx hs (hc s hs)⟩
  apply Delta.estimate (P:=invoice C.start k t (PH x δ) (PC x δ)) (U:=0)
    hr hv he ht hk hm hp (Early.axis_level k A B) hg
    (initial C.start k δ A B t) (fun s _ =>
      (total_deriv k δ A B t s).continuousAt.continuousWithinAt) hd
    (terminal C.start k A B t).le (Or.inr rfl) _ (terminal_weights hz k)
  simp [gauge]

#print axioms upper

end Prompt.Boost

end Dual

end
end Landau.Sharp
