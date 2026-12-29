module
public import Sharp.SplitHeat29TangentAbsorb
public import Sharp.SplitHeat29TangentInvoice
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

variable [NeZero d] {ι : Type} [Fintype ι] {B : Cloud ι d}

theorem finish (hv : MomentFlow ν) (he : ν 0 = B.start) (ht : 0 < t)
    (hk : ∀ i, Velocity.diagonal B.start i ≤ Velocity.diagonal B.start k)
    (hδ : diffusivity B.start k ≤ scale t)
    (hst : t ≤ 1/2) (hspin : SpinBound d t) (hen : EntropyBound d t)
    (hp : price d t ≤ 1/100/t)
    (h : Orbit.Terminal (gauge t (diffusivity B.start k)) (scheme B.start k t) B k t
      (book d t (diffusivity B.start k))) :
    ScaledD ν t+1/32*(diffusivity B.start k/t) ≤
      BeamModel.principal d t (Orbit.clock.u t)+BeamModel.allowance d t t := by
  have hs := h.standard
  have hd := hv.dim
  obtain ⟨E₀,_,_,_⟩ := universal_realization hd
  have hi := Shift.scaled_info (j:=k) E₀ hv he hs ht (Shift.actual_logs hd hs ht)
    zero_le_one (by rw [one_mul];exact hδ)
  rw [show (4:ℝ)+2*1=6 by norm_num] at hi
  have ha := paid ht (hs.diffusivity_nonneg hd k) (scale_range ht).1 (Shift.scale_top t) hi
    (hen ι B hs k hk hδ) (hspin ι B hs k hk hδ) hp
  have hx := h.raw hv he (Or.inl hst) (tilt k t) (bias k t)
  have h₁ : (scheme B.start k t).p t = target k t := evolve_top _ _
  have h₂ : (scheme B.start k t).u t = Orbit.clock.u t := rfl
  have h₃ : (gauge t (diffusivity B.start k)).κ = 1/2 := rfl
  rw [Profile.matrix,h.matrix_eq,h₁,h₂,h₃] at hx
  have hu := adjusted_sum hd hs k ht (tagInfo B (tagLogKernel B 0 t))
  dsimp only at hu
  rw [← Orbit.scaled]
  linarith only [hu,hx,ha]

#print axioms finish

end Tangent

end SplitHeat
end Dual
end
end Landau.Sharp
