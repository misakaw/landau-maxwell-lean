module
public import Sharp.TriMoment28Chain
@[expose] public section
namespace Landau.Sharp.TriMoment
noncomputable section
open Digits.Uni
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

open Set Filter Topology
variable {h q c : ℝ} {ι : Type}

variable (J : Scheme) (M : Model ι) [Fintype ι]
variable {ε : ℝ}

theorem refine_mesh (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ h ∈ Icc (0:ℝ) (1/N), J.Consistent M ε h := by
  have h : ∀ᶠ h in 𝓝[≥] (0:ℝ), J.Consistent M ε h := J.uniform_consistency M he
  obtain ⟨δ,hδ,hb⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp h)
  have hu : Tendsto (fun N : ℕ => (1:ℝ)/N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [hu.eventually (gt_mem_nhds hδ)] with N hn r hr
  refine hb ?_ hr.1
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hr.1]
  exact hr.2.trans_lt hn

variable [Nonempty ι]

theorem uniform_error (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ P Q, Chain J M N P Q → ∀ i,
      |(P N).moments M i-M.table.sol (Q N) i| < ε := by
  obtain ⟨C,hc,hg⟩ := exists_growth J M.mode
  have hf : 0 < (Average.start M.seed) growth + 1 := by linarith [(Average.start M.seed).growth_one]
  let δ := ε/2/(Real.exp (1+size M+C)*((Average.start M.seed) growth+1))
  have hd : 0 < δ := by unfold δ; positivity
  have heq : Real.exp (1+size M+C)*cost (Average.start M.seed) δ = ε/2 := by
    unfold cost δ
    field_simp
  filter_upwards [refine_mesh J M hd] with N hn P Q h i
  exact (h.error hc hg hd hn i).trans_lt (heq.trans_lt (half_lt_self he))

/-- Moment convergence for all the selected coordinates along varying end
times, including moving points of the entropy rectangle. -/
theorem convergence {N : ℕ → ℕ} {P : ℕ → ℕ → Average} {Q : ℕ → ℕ → ℝ}
    (hn : Tendsto N atTop atTop) (h : ∀ᶠ n in atTop, Chain J M (N n) (P n) (Q n))
    (hq : Tendsto (fun n => Q n (N n)) atTop (𝓝 q)) :
    Tendsto (fun n => (P n (N n)).moments M) atTop (𝓝 (M.table.sol q)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  have ha : Tendsto (fun n => M.table.sol (Q n (N n)) i) atTop (𝓝 (M.table.sol q i)) :=
    tendsto_pi_nhds.mp (((solution_continuous M).tendsto q).comp hq) i
  have he : Tendsto (fun n => (P n (N n)).moments M i - M.table.sol (Q n (N n)) i)
      atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [h,hn.eventually (uniform_error J M hε)] with n h₁ h₂
    rw [Real.dist_eq,sub_zero]
    exact h₂ _ _ h₁ i
  simpa only [sub_add_cancel,zero_add] using he.add ha

#print axioms uniform_error
#print axioms convergence

end
end Landau.Sharp.TriMoment
