module
public import Sharp.Lift29HotStable
public import Sharp.Lift29HotForward
public import Sharp.Lift29HotSignal
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096

namespace Dual
open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

namespace SplitHeat
namespace Hot
open Turn
variable {d n m : ℕ} {x z M p : Space d} {f g : Scalar d} {i j k : Fin d}
  {ν : Curve d} {μ : Measure (Space d)} {t s a b T r P l c v u : ℝ}

/-- The differential identity is required through degree n.
Continuity and differentiability of scalar evaluations of the chosen
linear extension hold even outside this finite-dimensional subspace. -/
structure AtDegree (n : ℕ) (W : ℝ → Form d) (M : ℝ → Space d)
    (ν : Curve d) (k : Fin d) (z : Space d) (T : ℝ) : Prop where
  start : W 0 = 0
  cont : ∀ f, ContinuousOn (fun t => W t f) (Icc 0 T)
  evolution : ∀ t ∈ Ioo 0 T, ∃ V : Form d,
    (∀ f, HasDerivAt (fun s => W s f) (V f) t) ∧
    ∀ {f : Scalar d}, Poly n f →
      V f = W t (Velocity.backward (M t) f) + 2/order d*(∫ x, twist k z f x ∂ν t)

variable {M' : ℝ → Space d} {W V : ℝ → Form d} {F : ℝ → Scalar d}

theorem approximate (n : ℕ) (h : Law M' ν) (hT : 0 ≤ T)
    (hM : ∀ i, ContinuousOn (fun t => M' t i) (Icc 0 T)) (k : Fin d) (z : Space d) :
    ∃ W, AtDegree n W M' ν k z T := by
  let B := Module.finBasis ℝ (Trial d n)
  obtain ⟨π,hπ⟩ := retract (tests d n)
  let P := B.equivFun.toLinearMap.comp π
  have hp (p : Trial d n) : P p.val = B.equivFun p := by
    change B.equivFun (π p.val) = _
    rw [hπ]
  obtain ⟨F,h₀,hf⟩ := forward _ (drift_cont B hM) _ (signal_cont B h k z) hT
  let W := fun t => (F t).toLinearMap.comp P
  refine ⟨W,?_,?_,?_⟩
  · ext f
    change F 0 (P f) = 0
    rw [h₀]
    rfl
  · intro f t ht
    exact (hf _ ht).continuousWithinAt.clm_apply continuousWithinAt_const
  intro t ht
  let V := drift B (M' t) (F t) + signal B k z (ν t)
  refine ⟨V.toLinearMap.comp P,?_,?_⟩
  · intro f
    have hd := (hf t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    have he := hd.clm_apply (hasDerivAt_const t (P f))
    rw [map_zero,add_zero] at he
    exact he
  intro f hq
  let p : Trial d n := ⟨f,hq⟩
  change F t (B.equivFun (op n (M' t) (B.equivFun.symm (P p.val)))) +
    signal B k z (ν t) (P p.val) =
      F t (P (Velocity.backward (M' t) p.val)) + 2/order d*(∫ x, twist k z p.val x ∂ν t)
  rw [hp,LinearEquiv.symm_apply_apply,← op_val (M' t) p,hp,signal_apply B h ht.1.le]

#print axioms approximate

end Hot
end SplitHeat
end Dual
end
end Landau.Sharp
