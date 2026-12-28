module
public import Sharp.ShiftLimit28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Shift

open Landau.Dynamics Landau.Velocity.Atom


variable [NeZero d] {j : Fin d} {τ A Z : ℕ → ℝ} {W : ℕ → Space d}
    {w : Space d} {ρ : ℕ → Measure (Space d)} {c z u R η : ℝ}

theorem local_increment (hd : 2 ≤ d) (hs : ∀ᶠ n in atTop, Standard (ρ n))
    (hδ : ∀ᶠ n in atTop, MinDiffusion (ρ n) (diffusivity (ρ n) j))
    (ht : Tendsto τ atTop (𝓝[>] 0))
    (hc : Tendsto (fun n => diffusivity (ρ n) j / τ n) atTop (𝓝 c))
    (hc₀ : 0 ≤ c)
    (ha : Tendsto A atTop (𝓝 a)) (hw : Tendsto W atTop (𝓝 w))
    (hW : ∀ᶠ n in atTop, W n j = 0)
    (hu : 0 < u) (R : ℝ) (hh : 0 < h) (hη : 0 < η) :
    ∀ᶠ n in atTop, ∀ z ∈ Icc u R,
      branch (ρ n) j (τ n) (A n) (W n) (z+h) - branch (ρ n) j (τ n) (A n) (W n) z < η := by
  have hw₀ : w j = 0 :=
    tendsto_nhds_unique_of_eventuallyEq (tendsto_pi_nhds.mp hw j) tendsto_const_nhds hW
  by_contra hn
  have hf : ∃ᶠ n in atTop, ∃ z ∈ Icc u R,
      η ≤ branch (ρ n) j (τ n) (A n) (W n) (z+h) -
        branch (ρ n) j (τ n) (A n) (W n) z := by
    simp only [Filter.Frequently,not_exists,not_and,not_le]
    exact hn
  obtain ⟨φ,hφ,hv⟩ := exists_seq_forall_of_frequently hf
  choose Z hZ he using hv
  obtain ⟨z,hz,ψ,hψ,hz'⟩ := isCompact_Icc.tendsto_subseq (x := Z) hZ
  have hm := hφ.comp hψ.tendsto_atTop
  have hl := line_diff (ρ := ρ ∘ (φ ∘ ψ)) (τ := τ ∘ (φ ∘ ψ)) hd
    (hm.eventually hs) (hm.eventually hδ) (ht.comp hm) (hc.comp hm)
    (ha.comp hm) (hw.comp hm) (hm.eventually hW) hz' h
  have hn' := ge_of_tendsto hl (Eventually.of_forall fun n => he (ψ n))
  exact (sub_nonpos.mpr (line_order hd hc₀ hw₀ a (hu.le.trans hz.1)
    (le_add_of_nonneg_right hh.le))).not_gt (hη.trans_le hn')

#print axioms local_increment

end Shift

end
end Landau.Sharp
