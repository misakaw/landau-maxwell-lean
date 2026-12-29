module
public import Sharp.Loom29Exchange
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
variable [NormedSpace ℝ F] {L : E →L[ℝ] F} {D : ℝ → F →L[ℝ] F}
  {f : ℝ → F}
/-- The limiting differential equations can be checked on the actual
state only. There is no requirement that every formal tensor is the
moment tensor of a probability distribution. -/
def Closes (G : ℕ → Grid T) (B : ℕ → ℕ → E →L[ℝ] E) (x : ℕ → ℕ → E)
    (L : E →L[ℝ] F) (D : ℝ → F →L[ℝ] F) : Prop :=
  ∀ᶠ n in atTop, ∀ i, i < (G n).size →
    L (B n i (x n i)) = D ((G n).time i) (L (x n i))

theorem Paired.consistent (h : Paired G A B)
    (hx : ∀ᶠ n in atTop, Evolves (G n) (A n) (x n))
    (h₀ : ∀ᶠ n in atTop, x n 0 = z) (hl : Closes G B x L D) :
    March.Consistent G D (fun n i => L (x n i)) := by
  obtain ⟨c,hc,ha⟩ := h.capped
  let K := Real.exp (c*T)*‖z‖
  have hk : 0 ≤ K := by unfold K;positivity
  intro ε he
  let r := ε/(‖L‖*K+1)
  have hr : 0 < r := div_pos he (by positivity)
  have hm : ‖L‖*(r*K) ≤ ε := by
    calc
      _ = r*(‖L‖*K) := by ring
      _ ≤ r*(‖L‖*K+1) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hr.le
      _ = ε := div_mul_cancel₀ _ (by positivity)
  filter_upwards [ha,h.close hr,hx,h₀,hl] with n ha' hd hx' hz hh
  intro i hi
  have hb : ‖x n i‖ ≤ K :=
    hx'.uniform ha' hc (le_of_eq (congrArg norm hz)) (Nat.le_of_lt hi)
  have hu : ‖L ((A n i-B n i) (x n i))‖ ≤ ε :=
    (L.le_opNorm _).trans ((mul_le_mul_of_nonneg_left
      (((A n i-B n i).le_opNorm _).trans
        (mul_le_mul (hd i hi) hb (norm_nonneg _) hr.le)) (norm_nonneg _)).trans hm)
  have hv := mul_le_mul_of_nonneg_left hu ((G n).nonneg hi)
  rw [_root_.sub_apply,map_sub,hh i hi] at hv
  dsimp only
  rw [hx' i hi,map_add,map_smul,add_sub_cancel_left,← smul_sub,norm_smul,
    Real.norm_of_nonneg ((G n).nonneg hi),mul_comm ε]
  exact hv

theorem Paired.projection (h : Paired G A B) (hg : March.Fine G)
    (hx : ∀ᶠ n in atTop, Evolves (G n) (A n) (x n))
    (h₀ : ∀ᶠ n in atTop, x n 0 = z) (hl : Closes G B x L D)
    (hd : ContinuousOn D (Icc 0 T)) (hf : ContinuousOn f (Icc 0 T))
    (hinit : L z = f 0)
    (hv : ∀ t ∈ Ioc 0 T, HasDerivAt f (D t (f t)) t) :
    Tendsto (fun n => L (x n (G n).size)) atTop (𝓝 (f T)) :=
  March.converge (x:=fun n i => L (x n i)) hg hd hf hv
    (h₀.mono fun _ hz => (congrArg L hz).trans hinit) (h.consistent hx h₀ hl)

#print axioms Paired.projection

end Loom
end
end Landau.Sharp
