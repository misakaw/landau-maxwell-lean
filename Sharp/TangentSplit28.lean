module
public import Sharp.TangentStreams28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Tangent

open ProbabilityTheory Landau.Velocity.Atom
open scoped NNReal

variable {q : ℕ} {j : Fin (q+1)} {v x : Space (q+1)} {c θ : ℝ}


variable {ι κ Ω A : Type} [MeasurableSpace Ω] [MeasurableSpace A] {P : Measure Ω}

theorem split_blocks {X : (ι ⊕ κ) → Ω → A}
    (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X P) :
    IndepFun (fun w i => X (Sum.inl i) w) (fun w i => X (Sum.inr i) w) P := by
  let S : Set (ι ⊕ κ) := Set.range Sum.inl
  let T : Set (ι ⊕ κ) := Set.range Sum.inr
  have hd : Disjoint S T := by
    rw [Set.disjoint_left]
    rintro _ ⟨i,rfl⟩ ⟨k,hk⟩
    cases hk
  let f (x : S → A) (i : ι) := x ⟨.inl i,i,rfl⟩
  let g (x : T → A) (k : κ) := x ⟨.inr k,k,rfl⟩
  have hf : Measurable f := Measurable.of_eval (fun i => measurable_pi_apply _)
  have hg : Measurable g := Measurable.of_eval (fun k => measurable_pi_apply _)
  exact (hi.indepFun_set S T hd hm).comp hf hg

variable (E : Experiment (q+1))

def Independent (j : Fin (q+1)) (a : ℝ) : Prop :=
  iIndepFun (fun i w (t : ℝ≥0) => signal E j a i t w) E.P

theorem transverse_indep (h : Independent E j a) :
    iIndepFun (fun i w => transverse E j a w i) E.P :=
  iIndepFun.precomp (g := Sum.inl) Sum.inl_injective h

theorem auxiliary_indep (h : Independent E j a) :
    iIndepFun (fun i w => auxiliary E j a w i) E.P :=
  iIndepFun.precomp (g := Sum.inr) Sum.inr_injective h

theorem joint_indep (h : Independent E j a) :
    IndepFun (transverse E j a) (auxiliary E j a) E.P :=
  split_blocks (X := fun i w (t : ℝ≥0) => signal E j a i t w)
    (fun i => Measurable.of_eval fun t => signal_meas E j a i t) h

end Tangent

end
end Landau.Sharp
