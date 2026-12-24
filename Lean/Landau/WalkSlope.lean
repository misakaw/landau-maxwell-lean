module

public import Landau.WalkIncrements

@[expose] public section

/-! The law of the limiting process has the prescribed derivative against each test. -/

namespace Landau.Velocity.Walk
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000


namespace System
variable {d : ℕ} [NeZero d] {S : System d} {μ : Measure (Space d)} [IsProbabilityMeasure μ]
  {H t ε : ℝ} {φ : Space d → ℝ}


theorem Controlled.observe_near (h : S.Controlled) (hμ : SecondMoments μ) (hh : 0 < H)
    (ht : 0 ≤ t) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (he : 0 < ε) :
    ∃ r > 0, ∀ᶠ n in refineNat, ∀ k : ℕ, |k*mesh H n-t| ≤ r →
      |S.observe μ H φ n k - pairing (S.curve μ H t) φ| ≤ ε := by
  obtain ⟨_,hg⟩ := h (t+1) (by linarith)
  obtain ⟨L,hl,hd⟩ := hg.grid_lipschitz μ hh hφ hc
  let r := min 1 (ε/(4*L))
  have hr : 0 < r := by unfold r; positivity
  have hr' : r * (4*L) ≤ ε := (le_div_iff₀ (by positivity : 0 < 4*L)).mp (min_le_right _ _)
  refine ⟨r,hr,?_⟩
  filter_upwards [hd,Metric.tendsto_nhds.mp (grid_limit hh ht) r hr,
    Metric.tendsto_nhds.mp (h.test_limit hμ hh ht hφ.continuous hc) _ (half_pos he)] with n hn hi hu
  rw [Real.dist_eq] at hi hu
  intro k hk
  have hp := mesh_pos hh n
  have h₁ : k*mesh H n ∈ Icc 0 (t+1) :=
    ⟨by positivity,by linarith [(abs_le.mp hk).2,show r ≤ 1 from min_le_left _ _]⟩
  have h₂ : grid (mesh H n) t*mesh H n ∈ Icc 0 (t+1) :=
    ⟨by positivity,by linarith [grid_lower hp ht]⟩
  have h₃ := (abs_sub_le ((k:ℝ)*mesh H n) t (grid (mesh H n) t * mesh H n)).trans
    (add_le_add hk (by rw [abs_sub_comm]; exact hi.le : |t-grid (mesh H n) t*mesh H n| ≤ r))
  have h₄ := (hn _ _ h₂ h₁).trans (mul_le_mul_of_nonneg_left h₃ hl.le)
  exact (abs_sub_le _ _ _).trans ((add_le_add h₄ hu.le).trans (by linarith only [hr']))

theorem Controlled.consistent (h : S.Controlled) (hμ : SecondMoments μ) (hh : 0 < H)
    (ht : 0 ≤ t) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    ConsistentAt H (S.observe μ H φ) t (pairing (S.curve μ H t) (S.op t φ)) := by
  intro ε he
  have hp : 0 < ε/3 := by positivity
  obtain ⟨_,hg⟩ := h (t+1) (by linarith)
  obtain ⟨δ,hδ,hu⟩ := S.op_modulus (t+1) hφ hc hp
  obtain ⟨r,hr,hv⟩ := h.observe_near hμ hh ht (S.op_smooth t hφ) (S.op_compact t hc) hp
  refine ⟨min 1 (min r (δ/2)),by positivity,?_⟩
  filter_upwards [hg.step_error μ hh hφ hc hp,hv] with n hn hn'
  intro k hk
  have hd := mesh_pos hh n
  obtain ⟨hk₀,hk₁,hk₂⟩ := (show |k*mesh H n-t| ≤ 1 ∧ |k*mesh H n-t| ≤ r ∧
      |k*mesh H n-t| ≤ δ/2 by simpa only [le_min_iff] using hk)
  have h₁ : k*mesh H n ∈ Icc 0 (t+1) := ⟨by positivity,by linarith [(abs_le.mp hk₀).2]⟩
  let _ := S.law_prob (μ := μ) (mesh H n) k
  have h₂ := pairing_diff (S.law μ (mesh H n) k) (S.op_smooth _ hφ).continuous
    (S.op_compact _ hc) (S.op_smooth t hφ).continuous (S.op_compact t hc)
    (hu _ h₁ t ⟨ht,by linarith⟩ (by linarith))
  have he₁ := abs_le.mp (hn _ h₁)
  have he₂ := abs_le.mp h₂
  have he₃ := abs_le.mp (hn' k hk₁)
  unfold observe at he₁ he₃ ⊢
  apply abs_le.mpr
  constructor
  · linarith only [he₁.1,mul_le_mul_of_nonneg_left he₂.1 hd.le,mul_le_mul_of_nonneg_left he₃.1 hd.le]
  · linarith only [he₁.2,mul_le_mul_of_nonneg_left he₂.2 hd.le,mul_le_mul_of_nonneg_left he₃.2 hd.le]

theorem Controlled.deriv (h : S.Controlled) (hμ : SecondMoments μ) (hh : 0 < H)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (ht : 0 < t) :
    HasDerivAt (fun u => pairing (S.curve μ H u) φ) (pairing (S.curve μ H t) (S.op t φ)) t :=
  (h.consistent hμ hh ht.le hφ hc).derivative hh ht
    (fun _ hs => h.test_limit hμ hh hs hφ.continuous hc)

end System
end
end Landau.Velocity.Walk
