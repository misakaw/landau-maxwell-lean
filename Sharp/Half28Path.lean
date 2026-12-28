module
public import Sharp.ShiftEntropy28
public import Sharp.ObservationLaw
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Half

open Landau.Dynamics Landau.Velocity.Atom

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {β : ℝ}

variable [IsProbabilityMeasure P]

theorem support_exact {F : ℝ → ℝ} (hf : DifferentiableAt ℝ F a)
    (hs : ∀ z, (z-a)*b-(z-a)^2*r ≤ F z-F a) :
    deriv F a = b := by
  let H : ℝ → ℝ := fun u => F u-F a - ((u-a)*b-(u-a)^2*r)
  have hm : IsLocalMin H a := by
    refine Filter.Eventually.of_forall fun u => ?_
    change H a ≤ H u
    dsimp [H]
    simpa using sub_nonneg.mpr (hs u)
  have hd : HasDerivAt H (deriv F a-b) a := by
    have hi := (hasDerivAt_id' a).sub_const a
    apply ((hf.hasDerivAt.sub_const (F a)).sub
      ((hi.mul_const b).sub ((hi.pow 2).mul_const r))).congr_deriv
    simp
  exact sub_eq_zero.mp (hm.hasDerivAt_eq_zero hd)

theorem pair (hd : 2 ≤ d) (hb : 0 < β) {R : Curve d} {F : ℝ → ℝ}
    (Y : ℝ → Ω → Space d) (W : Ω → Space d)
    (hp : ∀ z, IsProbabilityMeasure (R z)) (hm : ∀ z, SecondMoments (R z))
    (hl : ∀ z, MeasurePreserving (Y z) P (R z))
    (he : ∀ z, Moving.H (law (logMix (R z) 1 β)) = F z)
    (hv : ∀ p q w, Y q w - Y p w = (q-p) • W w)
    (hf : DifferentiableAt ℝ F a) :
    deriv F a = workPair (P.prod (normalNoise d β)) (logMix (R a) 1 β)
      (observe (Y a) 1) (fun x => W x.1) := by
  let X := fun z => observe (Y z) 1
  have := normalNoise_prob d hb
  have ho (z : ℝ) : MeasurePreserving (X z) (P.prod (normalNoise d β))
      (law (logMix (R z) 1 β)) := observe_law (hl z) 1 hb
  have hx (p q : ℝ) (z : Ω × Space d) : X q z-X p z = (q-p) • W z.1 := by
    simp only [X,observe,one_smul,add_sub_add_left_eq_sub,hv]
  apply support_exact (r:=speedSq (P.prod (normalNoise d β)) (fun x => W x.1)/(2*β)) hf
  intro z
  have hh := Shift.logMix_path_drop hd β a z hb hp hm X (fun x => W x.1) hx (ho a) (ho z)
  rw [he,he,mul_div_assoc] at hh
  linarith only [hh]

omit [IsProbabilityMeasure P] in
theorem speed_mem {R : Curve d} (Y : ℝ → Ω → Space d) (W : Ω → Space d)
    (hm : ∀ z, SecondMoments (R z)) (hl : ∀ z, MeasurePreserving (Y z) P (R z))
    (hv : ∀ p q w, Y q w - Y p w = (q-p) • W w) (i : Fin d) :
    MemLp (fun x => W x i) 2 P := by
  have he : (fun x => W x i) = (fun x => Y 1 x i) - (fun x => Y 0 x i) := by
    funext x
    simpa using congrFun (hv 0 1 x).symm i
  rw [he]
  exact (((hm 1).velocity i).comp_measurePreserving (hl 1)).sub
    (((hm 0).velocity i).comp_measurePreserving (hl 0))

#print axioms pair
#print axioms speed_mem

end Half

end
end Landau.Sharp
