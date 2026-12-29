module
public import Sharp.March29Grid
@[expose] public section
namespace Landau.Sharp
open Set Filter Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace March
variable {d : ℕ}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F G : ℝ → E} {T a b ε δ : ℝ}
variable {A : ℝ → E →L[ℝ] E} {X Y : ℕ → E} {c : ℝ}

theorem Grid.estimate {r : Grid T} (he : 0 ≤ ε) (hc : 0 ≤ c)
    (ha : ∀ t ∈ Icc 0 T, ‖A t‖ ≤ c) (hi : X 0 = Y 0)
    (hx : r.Accurate A X ε) (hy : r.Accurate A Y ε) {i : ℕ} (hi' : i ≤ r.size) :
    ‖X i-Y i‖ ≤ 2*ε*r.time i*Real.exp (c*r.time i) := by
  induction i with
  | zero => simp only [hi,sub_self,norm_zero,r.first,mul_zero,zero_mul,le_refl]
  | succ i ih =>
    have hh := r.nonneg hi'
    have ht := (r.mem (Nat.le_of_succ_le hi')).1
    have hl := stability _ (ha _ (r.mem (Nat.le_of_succ_le hi'))) hh (hx i hi') (hy i hi')
    have hg := growth hc (show 0 ≤ 2*ε by positivity) ht hh
    rw [r.shift] at hg
    exact hl.trans ((add_le_add (mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hi'))
      (by positivity)) le_rfl).trans hg)

def Fine (r : ℕ → Grid T) : Prop :=
  ∀ δ, 0 < δ → ∀ᶠ n in atTop, ∀ i, i < (r n).size → (r n).dt i < δ

def Consistent (r : ℕ → Grid T) (A : ℝ → E →L[ℝ] E) (x : ℕ → ℕ → E) : Prop :=
  ∀ ε, 0 < ε → ∀ᶠ n in atTop, (r n).Accurate A (x n) ε

variable {r : ℕ → Grid T} {x : ℕ → ℕ → E}

theorem Fine.sample (hr : Fine r) (ha : ContinuousOn A (Icc 0 T))
    (hf : ContinuousOn F (Icc 0 T))
    (hd : ∀ t ∈ Ioc 0 T, HasDerivAt F (A t (F t)) t) :
    Consistent r A (fun n i => F ((r n).time i)) := by
  intro ε he
  obtain ⟨δ,hδ,hu⟩ := uniform_step hf hd (ha.clm_apply hf) he
  filter_upwards [hr _ hδ] with n hn
  exact fun i hi => hu _ _ ((r n).mem (Nat.le_of_lt hi)).1 ((r n).asc i hi)
    ((r n).mem hi).2 (hn i hi)

/-- Convergence of variable-step approximations of a finite system.
No derivative or density at the initial point is required. -/
theorem converge (hr : Fine r) (ha : ContinuousOn A (Icc 0 T))
    (hf : ContinuousOn F (Icc 0 T))
    (hd : ∀ t ∈ Ioc 0 T, HasDerivAt F (A t (F t)) t)
    (hx : ∀ᶠ n in atTop, x n 0 = F 0) (hc : Consistent r A x) :
    Tendsto (fun n => x n (r n).size) atTop (𝓝 (F T)) := by
  obtain ⟨c,hc'⟩ := isCompact_Icc.exists_bound_of_continuousOn ha
  let b := max c 0
  have hb : 0 ≤ b := le_max_right _ _
  have hb' : ∀ t ∈ Icc 0 T, ‖A t‖ ≤ b := fun t h => (hc' _ h).trans (le_max_left _ _)
  have ht : 0 ≤ T := by
    simpa only [(r 0).last] using ((r 0).mem le_rfl).1
  let K := 2*T*Real.exp (b*T)
  have hk : 0 ≤ K := by unfold K; positivity
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  let u := ε/(K+1)
  have hu : 0 < u := by unfold u; positivity
  have hl : 2*u*T*Real.exp (b*T) < ε := by
    have h : u*(K+1) = ε := div_mul_cancel₀ _ (by positivity)
    calc
      _ = u*K := by unfold K; ring
      _ < u*(K+1) := by linarith
      _ = _ := h
  filter_upwards [hx,hc _ hu,hr.sample ha hf hd _ hu] with n hi hn hh
  have he' := Grid.estimate (r := r n) (X := x n) (Y := fun i => F ((r n).time i)) hu.le hb hb' (by rw [(r n).first]; exact hi) hn hh
    (i := (r n).size) le_rfl
  simp only [(r n).last] at he'
  rw [dist_eq_norm]
  exact he'.trans_lt hl

#print axioms converge

end March
end
end Landau.Sharp
