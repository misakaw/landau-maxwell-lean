module
public import Sharp.MovingPenalty28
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


variable [NeZero d] {I : ℕ → Type} [∀ n, Fintype (I n)]
    {A : ∀ n, Cloud (I n) d} {τ : ℕ → ℝ} {ε M R c θ : ℝ}

/-- Compactness is only applied to the selected, rescaled label. The
other labels need not be bounded or have limits. -/
theorem extract_limit (hd : 2 ≤ d) (hs : ∀ n, Standard (A n).start)
    (hδ : ∀ n, MinDiffusion (A n).start (diffusivity (A n).start j))
    (ht : Tendsto τ atTop (𝓝[>] 0))
    (hc : Tendsto (fun n => diffusivity (A n).start j / τ n) atTop (𝓝 c))
    (hθ : 0 < θ)
    (hb : ∀ᶠ n in atTop, ∃ k, r2 (label j (τ n) ((A n).z k)) ≤ R ∧
      ε < excess (tagFlow (A n) k) θ (τ n)) :
    ∃ v : Space d, ε ≤ increment j c θ v := by
  obtain ⟨φ,hφ,hq⟩ := exists_seq_forall_of_frequently hb.frequently
  choose k hr hx using hq
  let V := fun n => label j (τ (φ n)) ((A (φ n)).z (k n))
  have hu : ∀ n, V n ∈ Metric.closedBall (0:Space d) (Real.sqrt R) := by
    intro n
    rw [Metric.mem_closedBall,dist_zero_right]
    exact Real.le_sqrt_of_sq_le ((Walk.norm_sq _).trans (hr n))
  obtain ⟨v,_,ψ,hψ,hl⟩ := (isCompact_closedBall (0:Space d) (Real.sqrt R)).tendsto_subseq
    (x := V) hu
  have hmap := hφ.comp hψ.tendsto_atTop
  have hm := increment_limit (I := fun n => I (φ (ψ n))) (B := fun n => A (φ (ψ n)))
    (k := fun n => k (ψ n)) hd (fun n => hs _) (fun n => hδ _)
    (ht.comp hmap) (hc.comp hmap) hl hθ
  exact ⟨v,ge_of_tendsto hm (Eventually.of_forall fun n => (hx (ψ n)).le)⟩

theorem extract_increment (hd : 2 ≤ d) (hs : ∀ n, Standard (A n).start)
    (hδ : ∀ n, MinDiffusion (A n).start (diffusivity (A n).start j))
    (ht : Tendsto τ atTop (𝓝[>] 0))
    (hc : Tendsto (fun n => diffusivity (A n).start j / τ n) atTop (𝓝 c))
    (hθ : 0 < θ) (hε : 0 < ε) (hM : 0 < M)
    (hm : ∀ᶠ n in atTop, (∑ k, (A n).p k * penalty (A n) j θ (τ n) k) ≤ M)
    (hx : ∀ᶠ n in atTop, ε < ∑ k, (A n).p k * excess (tagFlow (A n) k) θ (τ n)) :
    ∃ v : Space d, 0 < increment j c θ v := by
  obtain ⟨R,hR⟩ := select_bounded hd hε hM
  have hb : ∀ᶠ n in atTop, ∃ k, r2 (label j (τ n) ((A n).z k)) ≤ R ∧
      ε/2 < excess (tagFlow (A n) k) θ (τ n) := by
    have hhalf : (1:ℝ)/2 < 1 := by norm_num
    filter_upwards [ht.eventually self_mem_nhdsWithin,hm,hx,
      (Small.factor_one d ht).eventually (lt_mem_nhds hhalf),
      (Small.factor_one d (time_mul hθ ht)).eventually (lt_mem_nhds hhalf)]
      with n hn hmn hxn h₁ h₂
    exact hR (A n) j θ (τ n) (hs n) hn hθ (le_of_lt h₁) (le_of_lt h₂) (hδ n) hmn hxn
  obtain ⟨v,hv⟩ := extract_limit (A := A) hd hs hδ ht hc hθ hb
  exact ⟨v,(half_pos hε).trans_le hv⟩

#print axioms extract_increment

end Moving

end
end Landau.Sharp
