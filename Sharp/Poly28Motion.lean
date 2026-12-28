module
public import Sharp.Poly28Linear
public import Sharp.Poly28Coord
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

variable {M : ℝ → Space d} {Q : ℝ → Trial d n} {T : ℝ} {F : ℝ → Space d → ℝ}

/-- Backward equation with prescribed forcing. The derivative at either
endpoint is taken within the segment. -/
def Running (M : ℝ → Space d) (a b : ℝ) (Q : ℝ → Trial d n)
    (F : ℝ → Space d → ℝ) : Prop :=
  (∀ t, Poly n (F t)) ∧ ∀ t ∈ Icc a b, Jet (Icc a b) t F (-Velocity.backward (M t) (F t) + (Q t).val)

theorem backward_segment {n : ℕ} (Q : ℝ → Trial d n) (hQ : ∀ B : Module.Basis (Fin (Module.finrank ℝ (Trial d n))) ℝ (Trial d n),
      ContinuousOn (fun t => B.equivFun (Q t)) (Icc 0 T))
    (hM : ∀ i, ContinuousOn (fun t => M t i) (Icc 0 T)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a b, 0 ≤ a → a ≤ b → b ≤ T → b-a ≤ δ →
      ∀ f : Space d → ℝ, Poly n f →
        ∃ F : ℝ → Space d → ℝ, F b = f ∧ Running M a b Q F := by
  let B := Module.finBasis ℝ (Trial d n)
  obtain ⟨δ,hδ,H⟩ := affine_segment _ (conjugate_cont B hM) _ (hQ B)
  refine ⟨δ,hδ,?_⟩
  intro a b ha hab hb hδ' f hf
  let p : Trial d n := ⟨f,hf⟩
  obtain ⟨x,hx,hx'⟩ := H _ _ ha hab hb hδ' (B.equivFun p)
  refine ⟨fun t => (B.equivFun.symm (x t)).val,?_,
    fun t => trial_poly (B.equivFun.symm (x t)),?_⟩
  · change (B.equivFun.symm (x b)).val = p.val
    rw [hx,LinearEquiv.symm_apply_apply]
  intro t ht
  have hh := jet_of_coeff B (hx' t ht)
  have he : B.equivFun.symm ((conjugate B (-op n (M t))) (x t)) =
      -op n (M t) (B.equivFun.symm (x t)) :=
    B.equivFun.symm_apply_apply ((-op n (M t)) (B.equivFun.symm (x t)))
  rw [map_add,he,LinearEquiv.symm_apply_apply,Submodule.coe_add,Submodule.coe_neg,op_val] at hh
  exact hh

/-- Transfer a bound for a finite family of tests, with independent
terminal data, by solving on segments of a common length. -/
theorem propagate {ι : Type*} (hQ : ∀ B : Module.Basis (Fin (Module.finrank ℝ (Trial d n))) ℝ (Trial d n),
      ContinuousOn (fun t => B.equivFun (Q t)) (Icc 0 T))
    (hT : 0 ≤ T)
    (hM : ∀ i, ContinuousOn (fun t => M t i) (Icc 0 T))
    (P : ℝ → (ι → Space d → ℝ) → Prop)
    (init : ∀ f, (∀ i, Poly n (f i)) → P 0 f)
    (step : ∀ a b, 0 ≤ a → a ≤ b → b ≤ T →
      ∀ F : ι → ℝ → Space d → ℝ, (∀ i, Running M a b Q (F i)) →
        P a (fun i => F i a) → P b (fun i => F i b)) :
    ∀ f, (∀ i, Poly n (f i)) → P T f := by
  obtain ⟨δ,hδ,H⟩ := backward_segment Q hQ hM
  apply segment_induction hT hδ (fun t => ∀ f, (∀ i, Poly n (f i)) → P t f) init
  intro a b ha hab hb hs h f hf
  choose F he hF using fun i => H a b ha hab hb hs _ (hf i)
  have hu := step _ _ ha hab hb F hF (h _ fun i => (hF i).1 a)
  rwa [show (fun i => F i b) = f from funext he] at hu

#print axioms backward_segment
#print axioms propagate

end Dual

end
end Landau.Sharp
