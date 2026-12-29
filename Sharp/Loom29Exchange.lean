module
public import Sharp.Loom29Stability
public import Sharp.Loom29Compact
@[expose] public section
namespace Landau.Sharp
open Set Filter Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Loom

open March (Grid)
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  {T b c ε δ : ℝ} {G : ℕ → Grid T}
  {A B : ℕ → ℕ → E →L[ℝ] E} {x y : ℕ → ℕ → E} {z : E}
theorem grid_nonneg (g : Grid T) : 0 ≤ T := by
  simpa only [g.first] using (g.mem (Nat.zero_le _)).2

theorem Paired.loss (h : Paired G A B) (hb : 0 ≤ b)
    (hx : ∀ᶠ n in atTop, Evolves (G n) (A n) (x n))
    (hy : ∀ᶠ n in atTop, Evolves (G n) (B n) (y n))
    (h₀ : ∀ᶠ n in atTop, x n 0 = y n 0 ∧ ‖y n 0‖ ≤ b) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ i, i ≤ (G n).size → ‖x n i-y n i‖ ≤ ε := by
  obtain ⟨c,hc,ha⟩ := h.capped
  obtain ⟨c',hc',hb'⟩ := h.symm.capped
  have ht := grid_nonneg (G 0)
  let M := Real.exp (c'*T)*b
  have hm : 0 ≤ M := mul_nonneg (Real.exp_pos _).le hb
  let K := M*T*Real.exp (c*T)
  have hk : 0 ≤ K := by unfold K;positivity
  let r := ε/(K+1)
  have hr : 0 < r := div_pos he (by positivity)
  have hr' : r*M*T*Real.exp (c*T) ≤ ε := by
    rw [mul_assoc r,mul_assoc r]
    exact (mul_le_mul_of_nonneg_left (show K ≤ K+1 from le_add_of_nonneg_right zero_le_one)
      hr.le).trans_eq (div_mul_cancel₀ _ (by positivity))
  filter_upwards [ha,hb',h.close hr,hx,hy,h₀] with n ha' hb'' hd hx' hy' h₀'
  intro i hi
  have hv (j : ℕ) (hj : j ≤ (G n).size) := hy'.uniform (c:=c') hb'' hc' h₀'.2 hj
  have ht' := (G n).mem hi
  exact (hx'.compare hy' ha' hc hm hv hr.le hd hi h₀'.1).trans
    ((mul_le_mul (mul_le_mul_of_nonneg_left ht'.2 (mul_nonneg hr.le hm))
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht'.2 hc))
      (Real.exp_pos _).le (by positivity)).trans hr')

theorem Paired.exchange (h : Paired G A B)
    (hx : ∀ᶠ n in atTop, Evolves (G n) (A n) (x n))
    (hy : ∀ᶠ n in atTop, Evolves (G n) (B n) (y n))
    (h₀ : ∀ᶠ n in atTop, x n 0 = z ∧ y n 0 = z) :
    Tendsto (fun n => x n (G n).size-y n (G n).size) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have h₀' := h₀.mono fun _ hn => And.intro (hn.1.trans hn.2.symm)
    (le_of_eq (congrArg norm hn.2))
  filter_upwards [h.loss (norm_nonneg _) hx hy h₀' (half_pos he)] with n hn
  rw [dist_zero_right]
  exact (hn _ le_rfl).trans_lt (half_lt_self he)

theorem Paired.transfer (h : Paired G A B)
    (hx : ∀ᶠ n in atTop, Evolves (G n) (A n) (x n))
    (hy : ∀ᶠ n in atTop, Evolves (G n) (B n) (y n))
    (h₀ : ∀ᶠ n in atTop, x n 0 = z ∧ y n 0 = z)
    {v : E} (ht : Tendsto (fun n => y n (G n).size) atTop (𝓝 v)) :
    Tendsto (fun n => x n (G n).size) atTop (𝓝 v) := by
  simpa only [sub_add_cancel,zero_add] using (h.exchange hx hy h₀).add ht

#print axioms Paired.exchange
#print axioms Paired.transfer

end Loom
end
end Landau.Sharp
