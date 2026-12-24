module

public import NewBounds.Charge

@[expose] public section


namespace Landau.Velocity.Gap
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

variable {d : ℕ} {μ : Measure (Space d)} {ν ξ : Curve d} {t : ℝ}

open Landau.Dynamics Landau.High Landau.Velocity.Improved
variable {a b r s : ℝ} {U : Path d} {M : ℝ → Fin d → ℝ}




variable {c : ℝ}


variable {f : ℝ → Space d → ℝ}

private theorem transformed_limit {C : ℝ} (hC : 0 < C)
    {p : Space d → ℝ} (hp : Density p) (hs : Standard (densityMeasure p))
    (hd : 2 ≤ d) (hi : closedD p ≠ ⊤) :
    Tendsto (fun n => ratio C (regProd p n)) atTop (𝓝 (fraction C (closedD p))) := by
  have he := hp.regProd_limit hs hd hi
  rw [fraction,ite_eq_right hi,ratio]
  exact he.div (tendsto_const_nhds.add he) (add_pos_of_pos_of_nonneg hC ENNReal.toReal_nonneg).ne'

/-- An explicit covariance correction to the nonlinear comparison for
every normalized density solution, including infinite starting cost.
The split point c may be selected anywhere between the two times. -/
theorem normalized (h : DensitySolution f) (h₀ : Standard (densityPath f 0))
    (ha : 0 ≤ a) (hab : a < b) (hac : a ≤ c) (hcb : c ≤ b) :
    let C := bound d
    let R := fraction C (closedD (f a))
    let H := imbalance (diffusivity (densityPath f b))
    fraction C (closedD (f b)) + charge C a c b R H ≤ Real.exp (-2*(b-a))*R := by
  have hf := h.weakEq.momentFlow h₀
  have hd := hf.dim
  have hC := positive hd
  have hb := ha.trans_lt hab
  have ht := transformed_limit hC (h.slices b hb.le) (hf.normal b hb.le)
    hd (h.sharp.finite hb)
  have hu := smooth_limit hf hb
  let R := fraction (bound d) (closedD (f a))
  let z := fun n => if closedD (f a) = ⊤ then (1:ℝ) else ratio (bound d) (regProd (f a) n)
  have hz : Tendsto z atTop (𝓝 R) := by
    by_cases hi : closedD (f a) = ⊤
    · simp only [z,R,fraction,hi,ite_true]
      exact tendsto_const_nhds
    simp only [z,ite_eq_right hi]
    exact transformed_limit hC (h.slices a ha) (hf.normal a ha) hd hi
  have hp (n : ℕ) : 0 ≤ regProd (f a) n := hf.smoothed_nonneg (rescaling_reg n) ha
  have hle (n : ℕ) : ratio (bound d) (regProd (f a) n) ≤ z n ∧ z n ≤ 1 := by
    dsimp only [z]
    split
    · exact ⟨ratio_le hC (hp n),le_rfl⟩
    · exact ⟨le_rfl,ratio_le hC (hp n)⟩
  have hv : Tendsto (fun n => charge (bound d) a c b (z n)
      (imbalance (flowCoeff (densityPath f) (regR n) (regS n) b))) atTop
        (𝓝 (charge (bound d) a c b R (imbalance (diffusivity (densityPath f b))))) := by
    unfold charge
    exact (tendsto_const_nhds.mul ((hu.pow 2).div_const 128) |>.mul
      ((tendsto_const_nhds.sub (tendsto_const_nhds.mul hz)).pow 2)).div_const _
  exact le_of_tendsto_of_tendsto (ht.add hv) (hz.const_mul _)
    (Eventually.of_forall fun n => charged hf ha hac hcb n (hle n).2 (hle n).1)

theorem positive_charge {C R H : ℝ} (hC : 0 < C) (hR : R ≤ 1) (hH : H ≠ 0)
    (hac : a < c) (hcb : c < b) : 0 < charge C a c b R H := by
  have ht := Real.exp_lt_one_iff.mpr (show -2*(b-c) < 0 by linarith)
  have ht' := Real.exp_lt_one_iff.mpr (show -2*(c-a) < 0 by linarith)
  have hu : Real.exp (-2*(c-a))*R < 1 :=
    (mul_le_of_le_one_right (Real.exp_pos _).le hR).trans_lt ht'
  have h₁ := sub_pos.mpr ht
  have h₂ := sub_pos.mpr hu
  unfold charge
  positivity

end
end Landau.Velocity.Gap
