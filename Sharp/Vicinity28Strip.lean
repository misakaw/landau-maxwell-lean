module
public import Sharp.Vicinity28Seq
public import Sharp.TubeLower28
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

namespace Vicinity

theorem beam_axial (k : Fin 3) : AxialData (Beams.pair k).start k := by
  have hh := Tube.beam_zero k
  rw [diffusivity,div_eq_zero_iff] at hh
  exact (sub_eq_zero.mp (hh.resolve_right (order_pos (by decide : 2 ≤ 3)).ne')).symm

/-- On compact time intervals bounded away from zero the width is chosen
before the initial law and time. No uniform fourth moment is involved. -/
theorem strip3 (ha : 0 < a) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ k : Fin 3, ∀ μ : Measure (Space 3), Standard μ →
      diffusivity μ k ≤ δ → ∀ t ∈ Icc a Three.gate, Success μ k t := by
  rw [eventually_all]
  intro k
  by_contra hh
  have hf : ∃ᶠ δ in 𝓝[>] (0:ℝ), ∃ μ : Measure (Space 3), Standard μ ∧
      diffusivity μ k ≤ δ ∧ ∃ t ∈ Icc a Three.gate, ¬ Success μ k t := by
    simpa only [Filter.Frequently,not_exists,not_and,not_not] using hh
  obtain ⟨δ,hδ,hv⟩ := exists_seq_forall_of_frequently hf
  choose ρ hs hb T hT hbad using hv
  have he : Tendsto (fun n => diffusivity (ρ n) k) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_nhdsWithin_iff.mp hδ).1 (fun n => (hs n).diffusivity_nonneg (by decide) k) hb
  obtain ⟨u,hu,φ,hφ,hl⟩ := isCompact_Icc.tendsto_subseq (x:=T) hT
  have hg := seq3 (ρ:=ρ ∘ φ) (T:=T ∘ φ) (fun n => hs (φ n)) (Beams.standard k)
    (beam_axial k) (he.comp hφ.tendsto_atTop) hl (ha.trans_le hu.1)
    (fun n => ⟨ha.trans_le (hT _).1,(hT _).2⟩)
  obtain ⟨n,hn⟩ := hg.exists
  exact hbad (φ n) hn

#print axioms strip3

end Vicinity

end Dual

end
end Landau.Sharp
