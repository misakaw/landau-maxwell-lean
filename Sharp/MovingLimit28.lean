module
public import Sharp.MovingInterpolate28
public import Sharp.MovingSystem28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Moving

open Landau.Velocity.Atom

variable {j i k : Fin d} {v w : Space d}


variable {H : ℕ → ℝ} {V W : ℕ → Space d}

/-- Initial labels and covariances may vary together along an arbitrary
sequence. The parameter at infinity encodes all three limits. -/
theorem family (j : Fin d) (hh : Tendsto H atTop (𝓝 h))
    (hv : Tendsto V atTop (𝓝 v)) (hw : Tendsto W atTop (𝓝 w)) :
    ∃ S : ℝ → Walk.System d, Parametric S ∧ S 0 = system j h v w ∧
        ∀ n, S (tick n) = system j (H n) (V n) (W n) := by
  obtain ⟨H',hH',hH₀,hH⟩ := interpolate hh
  obtain ⟨V',hV',hV₀,hV⟩ := interpolate hv
  obtain ⟨W',hW',hW₀,hW⟩ := interpolate hw
  refine ⟨_,parameter j hH' hV' hW',?_,?_⟩
  · simp only [hH₀,hV₀,hW₀]
  · intro n; simp only [hH,hV,hW]

variable [NeZero d]

theorem terminal_limit (j : Fin d) (hh : Tendsto H atTop (𝓝 h))
    (hv : Tendsto V atTop (𝓝 v)) (hw : Tendsto W atTop (𝓝 w))
    {φ : Space d → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    Tendsto (fun n => pairing (terminal (system j (H n) (V n) (W n))) φ)
      atTop (𝓝 (pairing (terminal (system j h v w)) φ)) := by
  obtain ⟨S,hS,h₀,hx⟩ := family j hh hv hw
  have hl := (hS.converges hφ hc).comp tick_lim
  simpa only [Function.comp_def,h₀,hx] using hl

theorem terminal_moments (j : Fin d) (hh : Tendsto H atTop (𝓝 h))
    (hv : Tendsto V atTop (𝓝 v)) (hw : Tendsto W atTop (𝓝 w)) :
    ∃ C : ℝ, ∀ n, Integrable weight (terminal (system j (H n) (V n) (W n))) ∧
      (∫ x, weight x ∂terminal (system j (H n) (V n) (W n))) ≤ C := by
  obtain ⟨S,hS,_,hx⟩ := family j hh hv hw
  obtain ⟨C,hC⟩ := hS.moments
  refine ⟨C,fun n => ?_⟩
  rw [← hx n]
  exact hC _ ⟨(tick_pos n).le,tick_le n⟩

#print axioms terminal_limit
#print axioms terminal_moments

end Moving

end
end Landau.Sharp
