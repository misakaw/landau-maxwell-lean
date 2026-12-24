module

public import Landau.ClassicalTest

@[expose] public section

/-! The backward equation on an isotropic path is linear. -/

namespace Landau.Velocity
open MeasureTheory Set Filter Topology
open scoped ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000

variable {d : ℕ} {φ : Space d → ℝ} {ν : Curve d} {f : ℝ → Space d → ℝ}

theorem compact_sum {ι : Type*} (s : Finset ι) (F : ι → Space d → ℝ)
    (h : ∀ i, HasCompactSupport (F i)) : HasCompactSupport (fun x => ∑ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [HasCompactSupport,tsupport,Function.support]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

theorem compact_X (c : Channel d) (h : HasCompactSupport φ) :
    HasCompactSupport (X c φ) := (direction c).compact h

theorem compact_laplace (w : Channel d → ℝ) (h : HasCompactSupport φ) :
    HasCompactSupport (laplace w φ) :=
  compact_sum Finset.univ (fun c x => w c * X c (X c φ) x)
    (fun c => (compact_X c (compact_X c h)).mul_left (f := fun _ => w c))

theorem compact_backward (M : Fin d → ℝ) (h : HasCompactSupport φ) :
    HasCompactSupport (backward M φ) :=
  (compact_laplace (weights M (order d)) h).sub (euler_compact h)

@[fun_prop] theorem smooth_backward (M : Fin d → ℝ) (h : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (backward M φ) :=
  (smooth_laplace (weights M (order d)) h).sub (smooth_euler h)

structure IsotropicPath (ν : Curve d) : Prop where
  dim : 2 ≤ d
  iso : ∀ t, 0 ≤ t → Isotropic (ν t)
  cont : ∀ φ : Space d → ℝ, Continuous φ → HasCompactSupport φ →
    ContinuousOn (fun t => pairing (ν t) φ) (Ici 0)
  ode : ∀ φ : Space d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    ∀ t, 0 < t → HasDerivAt (fun u => pairing (ν u) φ)
      (pairing (ν t) (backward (fun _ => 1) φ)) t

theorem IsotropicPath.weak (h : IsotropicPath ν) : Weak ν where
  dim := h.dim
  finite t ht := by let _ := (h.iso t ht).prob; infer_instance
  second t ht := (h.iso t ht).toSecondMoments
  bounded _ _ := ⟨d,fun t ht => (h.iso t ht.1).toStandard.total.value.le⟩
  cont := h.cont
  absolute φ hφ hc t ht := (h.iso t ht).collision_absolute hφ hc
  equation φ hφ hc := by
    have hf := h.cont φ hφ.continuous hc
    have hg := h.cont _ (smooth_backward (fun _ => 1) hφ).continuous (compact_backward _ hc)
    exact (TimeEquation.of_deriv hf hg (h.ode φ hφ hc)).congr_on (fun _ _ => rfl)
      (fun t ht => ((h.iso t ht).collision h.dim hφ hc).symm)

theorem IsotropicPath.solution (h : IsotropicPath (densityPath f))
    (hv : ∀ t, 0 ≤ t → Density (f t)) : DensitySolution f :=
  ⟨hv,h.weak,((h.iso 0 le_rfl).mass_one.symm ▸ zero_lt_one : 0 < mass (densityPath f 0))⟩

end
end Landau.Velocity
