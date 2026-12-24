module

public import NewBounds.Mirrors

@[expose] public section

/-! For spherical initial data the optimal denominator is precisely d.
No input on the later symmetries or on finiteness at the origin. -/

namespace Landau.Velocity.Round
open MeasureTheory Set Filter Topology Dynamics Angular
open scoped ENNReal ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
variable {d : ℕ} {u : Space d → ℝ} {s t : ℝ}

/-- Keep the angular contribution separate, so this estimate works for
isotropic covariance even without angular symmetry. -/
theorem split [IsProbabilityMeasure (law u)] (h : Regular u)
    (hd : 2 ≤ d) (hm : ∀ i, diffusion u i = 1) :
    phi u (diffusion u) (order d) + 2 * production u (diffusion u) (order d) ≤
      -(2 * ((∑ i, info u i) - d)^2 / d) +
      (2*(Rotation.vMean u / order d) - 2/(order d)^2 * Rotation.nMean u) := by
  have hp : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hq := order_pos hd
  have hcoef (i : Fin d) : bCoef (diffusion u) (order d) i = 2 := by
    rw [bCoef,hm,div_eq_iff hq.ne',order]
    ring
  have hc : half (crossCost u (diffusion u)) = 0 := by
    simp [half,crossCost,hm]
  have hg : 0 ≤ half (costGrad u (diffusion u)) := by
    simp only [half,costGrad,hm,one_mul,planeGradient]
    exact div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => energy_nonneg _ _) (by norm_num)
  have hs : (∑ i, info u i)^2 ≤ (d:ℝ)*(∑ i, ∑ j, diagonalEnergy u i j) := by
    have hi := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (info u)
      (fun _ : Fin d => (1:ℝ))
    have hx : (∑ i, info u i)^2 ≤ (d:ℝ)*∑ i, (info u i)^2 := by
      simpa [mul_comm] using hi
    refine hx.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
      (h.hess_lower i).trans ?_) hp.le)
    exact Finset.single_le_sum (f := fun j => diagonalEnergy u i j)
      (fun _ _ => energy_nonneg _ _) (Finset.mem_univ i)
  have hb := mul_nonneg (div_nonneg (show (0:ℝ) ≤ 4 by norm_num) hq.le) hg
  have hsq := (div_le_iff₀ hp).mpr (show ((∑ i, info u i) - d)^2 ≤
      ((∑ i, ∑ j, diagonalEnergy u i j) - 2*(∑ i, info u i) + d)*d by nlinarith [hs])
  simp only [phi,production,fisher,hcoef,hm,one_mul,hc,mul_zero,sub_zero,← Finset.mul_sum]
  rw [mul_div_assoc (2:ℝ) (_^2)]
  linarith only [hsq,hb]

theorem rate [IsProbabilityMeasure (law u)] (h : Regular u)
    (hd : 2 ≤ d) (hm : ∀ i, diffusion u i = 1) (hs : ConstantOnSpheres u) :
    Improved.RateBound d u := by
  have hv : Rotation.vMean u = 0 := by
    simp [Rotation.vMean,half,hs.spin h.smooth,energy,bracket]
  have hn : Rotation.nMean u = 0 := by
    simp [Rotation.nMean,half,hs.spin h.smooth,energy,bracket,rot,D]
  have hprod : production u (diffusion u) (order d) = (∑ i, info u i) - d := by
    simp [production,fisher,hv,hm]
  have hi := split h hd hm
  rw [hv,hn,zero_div,mul_zero,mul_zero,sub_zero,add_zero] at hi
  unfold Improved.RateBound
  rw [hprod] at hi ⊢
  linarith only [hi]

theorem Invariant.comparison {ν : Curve d} {ρ σ : Space d → ℝ}
    (h₀ : Invariant (ν 0)) (h : Weak ν) (hn : Normalized (ν 0))
    (hs : 0 ≤ s) (hst : s < t)
    (hρ : Density ρ) (hσ : Density σ)
    (he : ν s = densityMeasure ρ) (he' : ν t = densityMeasure σ) :
    closedD σ ≤ extendedDecayProfile d (t-s) (closedD ρ) := by
  have hd := h.dim
  have hf := h.momentFlow (h₀.standard hn)
  have hp : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  refine Improved.endpoints hf hp hs hst ?_ hρ hσ he he'
  intro n a ha v hprob hr _
  let _ : IsProbabilityMeasure (law v) := hprob
  have ha' := hs.trans ha.1
  have hi := h₀.flow h hn ha'
  have hu := hi.isotropic (h.normalized_at hn ha') hd
  let _ := hu.prob
  apply rate hr hd _ (hi.mix _ _)
  intro i
  have hm := hu.toSecondMoments.mixed_temp i (regR n) (rescaling_reg n).2.1
  rw [hu.unit,mul_one,(rescaling_reg n).2.2] at hm
  change temp v i = 1 at hm
  rw [diffusion,hm]
  exact div_self (order_pos hd).ne'

theorem initial {f : ℝ → Space d → ℝ} (h : DensitySolution f)
    (hn : Normalized (densityPath f 0))
    (hr : ∀ x y, r2 x = r2 y → f 0 x = f 0 y) (hs : 0 ≤ s) (hst : s < t) :
    closedD (f t) ≤ extendedDecayProfile d (t-s) (closedD (f s)) :=
  (show Invariant (densityPath f 0) from of_radial hr).comparison h.weakEq hn hs hst
    (h.slices _ hs) (h.slices _ (hs.trans hst.le)) rfl rfl

theorem normalized_of_datum {f : ℝ → Space d → ℝ} (h : SmoothDatum f) :
    Normalized (densityPath f 0) := by
  refine ⟨h.weakEq.second _ le_rfl,⟨?_⟩,h.centered,h.trace⟩
  exact (ENNReal.toReal_eq_one_iff _).mp h.unit

end
end Landau.Velocity.Round
