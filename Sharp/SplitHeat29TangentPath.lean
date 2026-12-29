module
public import Sharp.SplitHeat29TangentRate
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

def LineTrial (d : ℕ) (T : ℝ) : Prop :=
  BeamModel.Trial d (trialHeat T) T (hotWeight T) (coldWeight T) (BeamModel.allowance d T)

def Rates (d : ℕ) (T : ℝ) : Prop :=
  ∀ δ ∈ Icc 0 (2*T), ∀ s ∈ Ioc 0 T, excess d T δ s ≤ 1/100/T^2

theorem differential (hd : 2 ≤ d) (hm : Standard μ) (k : Fin d)
    (hδ : diffusivity μ k ≤ scale T) (hT : T ≤ 1/4)
    (h : LineTrial d T) (hr : Rates d T) (hs : s ∈ Ioc 0 T) :
    ∃ v, HasDerivAt (book d T (diffusivity μ k)) v s ∧
      Orbit.due (gauge T (diffusivity μ k)) (scheme μ k T) μ k s
        (chordInfo μ 0 ((d:ℝ)/order d) s) ≤ v := by
  have hv := cap_positive hd hs.1
  have h₂ := hδ.trans (Shift.scale_top T)
  have hm' := hm.diffusivity_nonneg hd k
  unfold LineTrial at h
  obtain ⟨w,hw,he⟩ := h.rate s hs
  refine ⟨_,((h.derivative hd k hs hv).add hw).add (correction' hd k _ _ _),?_⟩
  have hx := (Orbit.clock_valid T).positive _ hs
  unfold expense at he
  have hz := L_pos hd h.weights.1 h.weights.2 hs.2
  rw [← BeamModel.projected hd hs.1 hv hx hz] at he
  refine (due_le hd hm k (by linarith only [h₂,hT]) hs).trans ?_
  exact add_le_add (sub_le_iff_le_add'.mp he)
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl (hr _ ⟨hm',h₂⟩ s hs)) hm')

theorem physical [NeZero d] {ι : Type} [Fintype ι] {B : Cloud ι d}
    (hv : MomentFlow ν) (he : ν 0 = B.start) (ht : 0 < T)
    (hk : ∀ i, Velocity.diagonal B.start i ≤ Velocity.diagonal B.start k)
    (hδ : diffusivity B.start k ≤ scale T) (hT : T ≤ 1/4)
    (h : LineTrial d T) (hr : Rates d T) :
    Orbit.Terminal (gauge T (diffusivity B.start k)) (scheme B.start k T) B k T
      (book d T (diffusivity B.start k)) := by
  have hs : Standard B.start := he ▸ hv.normal 0 le_rfl
  have hd := hv.dim
  refine Orbit.physical (Orbit.clock_valid T) hd (rich hd hs) hv he ht hk
    (target_pos ht k) (target_level k T) (gauge_valid _ _ _ _)
    (δ:=0) ⟨le_rfl,zero_le_one,hs.diffusivity_nonneg hd⟩
    (book_covers hd hs k T).le (book_cont hd k _ h) ?_
  intro s hst
  exact differential hd hs k hδ hT h hr (Ioo_subset_Ioc_self hst)

#print axioms differential
#print axioms physical

end Tangent

end SplitHeat
end Dual
end
end Landau.Sharp
