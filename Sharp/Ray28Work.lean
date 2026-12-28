module
public import Sharp.Ray28Separate
public import Sharp.SpeedLimit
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

namespace Ray

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ → Ω → Space d} {V : Ω → Space d}

theorem constant (P : Measure Ω) [IsFiniteMeasure P] (b : ℝ) :
    Separable P (fun _ _ => b) := by
  have h : RichMoments P (fun _ => (1:ℝ)) := fun _ => memLp_const _
  simpa using Separable.pure (u:=fun _ => b) (differentiable_const _) h

theorem along (hX : ∀ i, Separable P (fun s w => X s w i)) (hf : Poly n f) :
    Separable P (fun s w => f (X s w)) := by
  induction hf with
  | const _ a => exact constant P a
  | add _ _ h g => exact h.add g
  | smul a _ h => exact (constant P a).mul h
  | step _ h => exact h
  | coord i _ h => exact (hX i).mul h

omit [IsProbabilityMeasure P] in
theorem split (h : ∀ s t w, X t w-X s w = (t-s) • V w)
    (hx : ∀ t i, RichMoments P (fun w => X t w i)) (i : Fin d) :
    Separable P (fun s w => X s w i) := by
  have he : (fun s w => X s w i) =
      (fun s w => (1-s)*X 0 w i + s*X 1 w i) := by
    funext s w
    have h₀ := congrFun (h 0 s w) i
    have h₁ := congrFun (h 0 1 w) i
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at h₀ h₁
    linear_combination h₀ - s*h₁
  rw [he]
  exact (Separable.pure (u:=fun s => 1-s) (by fun_prop) (hx 0 i)).add
    (Separable.pure (u:=fun s => s) (by fun_prop) (hx 1 i))

omit [MeasurableSpace Ω] in
theorem tangent (h : ∀ s t w, X t w-X s w = (t-s) • V w) (a : ℝ) (w : Ω) :
    HasDerivAt (fun s => X s w) (V w) a := by
  have he : (fun s => X s w) = fun s => X 0 w + s • V w := by
    funext s
    simpa only [sub_zero,add_comm] using sub_eq_iff_eq_add.mp (h 0 s w)
  rw [he]
  have hh := ((hasDerivAt_id' a).smul_const (V w)).const_add (X 0 w)
  rw [one_smul] at hh
  exact hh

theorem derivative (h : ∀ s t w, X t w-X s w = (t-s) • V w)
    (hx : ∀ t i, RichMoments P (fun w => X t w i))
    (hy : ∀ i, MemLp (fun w => D i f (X a w)) 2 P)
    (hv : ∀ i, MemLp (fun w => V w i) 2 P) (hf : Poly n f) :
    HasDerivAt (fun s => ∫ w, f (X s w) ∂P) (workPair P f (X a) V) a := by
  obtain ⟨_,B,_,hb,hh⟩ := (along (split h hx) hf).paired a
  apply hh.congr_deriv
  have he : B = (fun w => ∑ i, D i f (X a w) * V w i) := by
    funext w
    have ha := (hf.smooth.differentiable (by simp) (X a w)).hasFDerivAt
    rw [(hb w).unique (ha.comp_hasDerivAt a (tangent h a w)),fderiv_apply_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [he]
  unfold workPair
  exact integral_finsetSum _ (fun i _ => (hy i).integrable_mul (hv i))

#print axioms derivative

end Ray

end Dual

end
end Landau.Sharp
