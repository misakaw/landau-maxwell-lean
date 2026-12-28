module
public import Sharp.PeakPass28
public import Sharp.PeakFisher28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Peak

open Landau.Velocity.Atom Landau.Dynamics

variable {m : ℕ} {A : Cloud (Fin m) d}


variable [NeZero d] {x : Point m d} {τ : ℕ → ℝ} {B : ℕ → Cloud (Fin m) d}

/-- Convergence of the true entropy production at moving positive times,
including when atoms coalesce or carry their energy off to infinity. -/
theorem convergence (hd : 2 ≤ d) (E : Experiment d) (hs : ∀ n, Standard (B n).start)
    (hu : Tendsto (fun n => code (B n)) atTop (𝓝 x))
    (ht : 0 < t) (hτ : Tendsto τ atTop (𝓝 t)) :
    Tendsto (fun n => ScaledD (E.pathLaw (B n).start) (τ n)) atTop (𝓝 (value x t)) := by
  have hx : Approachable x := ⟨B,hs,hu⟩
  obtain ⟨u,hv,_⟩ := slice_exists hd hx.valid ht
  have h := pass_flow (fun n => (E.velocity_solution (hs n) hd).1) ht hτ
    (derivative hd hx.valid ht hv) (entropy_limit hd E hs hu)
  rw [neg_neg] at h
  rw [value_eq hd hx.valid ht hv]
  exact (((hτ.const_mul 2).rexp.sub_const 1).mul h)

theorem code_eq (hd : 2 ≤ d) (E : Experiment d) (hs : Standard A.start) (ht : 0 < t) :
    value (code A) t = ScaledD (E.pathLaw A.start) t := by
  exact tendsto_nhds_unique
    (convergence hd E (B := fun _ => A) (fun _ => hs) tendsto_const_nhds ht
      (τ := fun _ => t) tendsto_const_nhds) tendsto_const_nhds

theorem section_upper (hd : 2 ≤ d) (hx : Approachable x) (ht : 0 < t) :
    value x t ≤ scaledSupremum d t := by
  obtain ⟨E,_,_,_⟩ := universal_realization hd
  obtain ⟨B,hs,hu⟩ := hx
  exact le_of_tendsto (convergence hd E hs hu ht (τ := fun _ => t) tendsto_const_nhds)
    (Eventually.of_forall fun n => Small.atomic_upper E hd ht (hs n))

theorem nonnegative (hd : 2 ≤ d) (hx : Approachable x) (ht : 0 < t) :
    0 ≤ value x t := by
  obtain ⟨E,_,_,_⟩ := universal_realization hd
  obtain ⟨B,hs,hu⟩ := hx
  exact ge_of_tendsto (convergence hd E hs hu ht (τ := fun _ => t) tendsto_const_nhds)
    (Eventually.of_forall fun _ => mul_nonneg (exp_pos ht).le ENNReal.toReal_nonneg)

#print axioms convergence
#print axioms code_eq
#print axioms section_upper

end Peak

end
end Landau.Sharp
