module
public import Sharp.March29Converge
@[expose] public section
namespace Landau.Sharp
open Set Filter Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Loom

open March (Grid)
variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  {T b c ε δ : ℝ} {G : ℕ → Grid T}
  {A B : ℕ → ℕ → E}
/-- The step can be chosen adversarially on each grid. This criterion
is particularly useful for a moving orthogonal frame. The common
limit may depend on the subsequence. -/
def Paired (G : ℕ → Grid T) (A B : ℕ → ℕ → E) : Prop :=
  ∀ (φ : ℕ → ℕ), Tendsto φ atTop atTop → ∀ i : ℕ → ℕ, (∀ n, i n < (G (φ n)).size) →
    ∃ ψ : ℕ → ℕ, Tendsto ψ atTop atTop ∧ ∃ z : E,
      Tendsto (fun n => A (φ (ψ n)) (i (ψ n))) atTop (𝓝 z) ∧
      Tendsto (fun n => B (φ (ψ n)) (i (ψ n))) atTop (𝓝 z)

theorem Paired.symm (h : Paired G A B) : Paired G B A := by
  intro φ hφ i hi
  obtain ⟨ψ,hψ,z,ha,hb⟩ := h φ hφ i hi
  exact ⟨ψ,hψ,z,hb,ha⟩

theorem Paired.map (h : Paired G A B) {f : E → F} (hf : Continuous f) :
    Paired G (fun n i => f (A n i)) (fun n i => f (B n i)) := by
  intro φ hφ i hi
  obtain ⟨ψ,hψ,z,ha,hb⟩ := h φ hφ i hi
  exact ⟨ψ,hψ,f z,(hf.tendsto z).comp ha,(hf.tendsto z).comp hb⟩

theorem Paired.close (h : Paired G A B) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ i, i < (G n).size → ‖A n i-B n i‖ ≤ ε := by
  by_contra hn
  obtain ⟨φ,hφ,hb⟩ := exists_seq_forall_of_frequently (not_eventually.mp hn)
  push Not at hb
  choose i hi hc using hb
  obtain ⟨ψ,_,z,ha,hb⟩ := h φ hφ i hi
  have hu := (ha.sub hb).norm
  rw [sub_self,norm_zero] at hu
  obtain ⟨n,hn⟩ := (hu.eventually (gt_mem_nhds he)).exists
  exact (hc (ψ n)).not_ge hn.le

theorem Paired.capped (h : Paired G A B) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ᶠ n in atTop, ∀ i, i < (G n).size → ‖A n i‖ ≤ c := by
  by_contra hn
  have hs (m : ℕ) : ∃ n, m ≤ n ∧ ∃ i, i < (G n).size ∧ (m:ℝ) < ‖A n i‖ := by
    have hf : ¬ ∀ᶠ n in atTop, ∀ i, i < (G n).size → ‖A n i‖ ≤ (m:ℝ) :=
      fun he => hn ⟨m,Nat.cast_nonneg _,he⟩
    obtain ⟨n,hm,hx⟩ := frequently_atTop.1 (not_eventually.mp hf) m
    push Not at hx
    exact ⟨n,hm,hx⟩
  choose φ hφ i hi hb using hs
  obtain ⟨ψ,hψ,z,ha,_⟩ := h φ (tendsto_atTop_mono hφ tendsto_id) i hi
  have hc : Tendsto (fun n => (ψ n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hψ
  obtain ⟨n,hn,hu⟩ := ((hc.eventually (eventually_ge_atTop (‖z‖+1))).and
    (ha.norm.eventually (gt_mem_nhds (lt_add_of_pos_right _ zero_lt_one)))).exists
  exact (hb (ψ n)).not_ge (hu.le.trans hn)

#print axioms Paired.close
#print axioms Paired.capped

end Loom
end
end Landau.Sharp
