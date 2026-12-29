module
public import Sharp.Orientation29Local
@[expose] public section
namespace Landau.Sharp
open Set Filter Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Orientation

open March (Grid Fine)
open Intrinsic (exprel exp_sub)
variable {T h t M ε a b z r : ℝ} {F J : ℝ → ℝ}
    {g : Grid T} {n : ℕ} {G : ℕ → Grid T}
variable {X R : ℕ → ℕ → ℝ}

theorem scalar_error (hG : Fine G) (hF : Continuous F) (hJ : Continuous J)
    (hf : F 0 < 0) (hR : ∀ m i, i < (G m).size → |R m i| ≤ M)
    (hi : ∀ m, X m 0 = z) (hX : ∀ m i, i < (G m).size →
      X m (i+1) = (1+(G m).dt i*F ((G m).dt i))*X m i +
        (G m).dt i^2*J ((G m).dt i)*R m i) (he : 0 < ε) :
    ∀ᶠ m in atTop, ∀ i, i ≤ (G m).size →
      |X m i-Real.exp (F 0*(G m).time i)*z| ≤ ε*(G m).time i := by
  obtain ⟨δ,hδ,hu⟩ := small_charge hF hJ hf z M he
  filter_upwards [hG _ hδ] with m hm
  intro i h
  induction i with
  | zero => simp [hi,(G m).first]
  | succ i ih =>
    have hil : i < (G m).size := h
    have ht := ((G m).mem hil.le).1
    have hh := (G m).nonneg hil
    obtain ⟨hb,hc⟩ := hu _ ⟨hh,hm i hil⟩
    rw [hX _ _ hil,← (G m).shift]
    exact scalar_local ht hh hf (hR _ _ hil) hb (ih hil.le) hc

theorem scalar_limit (hG : Fine G) (hF : Continuous F) (hJ : Continuous J)
    (hf : F 0 < 0) (hR : ∀ m i, i < (G m).size → |R m i| ≤ M)
    (hi : ∀ m, X m 0 = z) (hX : ∀ m i, i < (G m).size →
      X m (i+1) = (1+(G m).dt i*F ((G m).dt i))*X m i +
        (G m).dt i^2*J ((G m).dt i)*R m i) {I : ℕ → ℕ} (hI : ∀ m, I m ≤ (G m).size) :
    Tendsto (fun m => X m (I m) - Real.exp (F 0*(G m).time (I m))*z)
      atTop (𝓝 0) := by
  have ht : 0 ≤ T := by simpa only [(G 0).last] using ((G 0).mem le_rfl).1
  refine Metric.tendsto_nhds.mpr fun η he => ?_
  let ε := η/(T+1)
  have he' : 0 < ε := by unfold ε; positivity
  filter_upwards [scalar_error hG hF hJ hf hR hi hX he'] with m hm
  rw [Real.dist_eq,sub_zero]
  exact (hm _ (hI m)).trans_lt (calc
    _ < ε*(T+1) := mul_lt_mul_of_pos_left
      (lt_of_le_of_lt ((G m).mem (hI m)).2 (lt_add_one _)) he'
    _ = η := div_mul_cancel₀ _ (by positivity))

#print axioms scalar_limit

end Orientation
end
end Landau.Sharp
