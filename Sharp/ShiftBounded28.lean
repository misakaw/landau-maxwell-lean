module
public import Sharp.ShiftCompact28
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

/-- Compactness is required only for the two parameters of a single
potential witness, not for the support of the prescribed initial law. -/
theorem bounded_increment (hd : 2 ≤ d) (hs : ∀ᶠ n in atTop, Standard (ρ n))
    (hδ : ∀ᶠ n in atTop, MinDiffusion (ρ n) (diffusivity (ρ n) j))
    (ht : Tendsto τ atTop (𝓝[>] 0))
    (hc : Tendsto (fun n => diffusivity (ρ n) j / τ n) atTop (𝓝 c))
    (hc₀ : 0 ≤ c) (B : ℝ) (hu : 0 < u) (R : ℝ) (hh : 0 < h) (hη : 0 < η) :
    ∀ᶠ n in atTop, ∀ a ∈ Icc (-B) B, ∀ w : Space d, w j = 0 → r2 w ≤ 1 →
      ∀ z ∈ Icc u R, branch (ρ n) j (τ n) a w (z+h) - branch (ρ n) j (τ n) a w z < η := by
  by_contra hn
  have hf : ∃ᶠ n in atTop, ∃ a ∈ Icc (-B) B, ∃ w : Space d, w j = 0 ∧ r2 w ≤ 1 ∧
      ∃ z ∈ Icc u R, η ≤ branch (ρ n) j (τ n) a w (z+h) -
        branch (ρ n) j (τ n) a w z := by
    simp only [Filter.Frequently,not_exists,not_and,not_le]
    exact hn
  obtain ⟨φ,hφ,hv⟩ := exists_seq_forall_of_frequently hf
  choose A hA W hW hW' Z hZ he using hv
  have hb : ∀ n, (A n,W n) ∈ Icc (-B) B ×ˢ Metric.closedBall (0:Space d) 1 := by
    intro n
    refine ⟨hA n,?_⟩
    rw [Metric.mem_closedBall,dist_zero_right]
    exact le_of_sq_le_sq ((Walk.norm_sq _).trans ((hW' n).trans_eq (by norm_num))) zero_le_one
  obtain ⟨p,_,ψ,hψ,hp⟩ :=
    (isCompact_Icc.prod (isCompact_closedBall (0:Space d) 1)).tendsto_subseq
      (x := fun n => (A n,W n)) hb
  have hm := hφ.comp hψ.tendsto_atTop
  have hap : Tendsto (A ∘ ψ) atTop (𝓝 p.1) := (continuous_fst.tendsto p).comp hp
  have hwp : Tendsto (W ∘ ψ) atTop (𝓝 p.2) := (continuous_snd.tendsto p).comp hp
  have hl := local_increment (ρ := ρ ∘ (φ ∘ ψ)) (τ := τ ∘ (φ ∘ ψ))
    (A := A ∘ ψ) (W := W ∘ ψ) (a := p.1) (w := p.2) hd (hm.eventually hs) (hm.eventually hδ)
    (ht.comp hm) (hc.comp hm) hc₀ hap hwp
    (Eventually.of_forall fun n => hW (ψ n)) hu R hh hη
  obtain ⟨n,hn'⟩ := hl.exists
  exact (he (ψ n)).not_gt (hn' _ (hZ (ψ n)))

#print axioms bounded_increment

end Shift

end
end Landau.Sharp
