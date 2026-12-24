module

public import Landau.RateIdentity

@[expose] public section

/-! The static theorem under the hypotheses in §2. Finite closed cost
supplies the first derivatives. Only strictly ordered pairs are required
for the mixed derivatives and the two rotations. -/

namespace Landau.Velocity
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000

variable {d : ℕ} {μ : Measure (Space d)} {ν ξ : Curve d} {t : ℝ}

variable {u : Space d → ℝ}

/-- Write the positive density as exp u in principal axes. -/
structure StaticHypotheses (u : Space d → ℝ) : Prop where
  standard : Standard (law u)
  smooth : ContDiff ℝ ∞ u
  finite : closedF (densityOf u) ≠ ⊤
  hess : ∀ i j, MemLp (D i (D j u)) 2 (law u)
  mixed : ∀ i j, i < j → ∀ k, MemLp (D k (rot i j u)) 2 (law u)
  double : ∀ i j, i < j → ∀ k l, k < l → MemLp (rot i j (rot k l u)) 2 (law u)

namespace StaticHypotheses

theorem channel (h : StaticHypotheses u) (hd : 2 ≤ d) (c : Channel d) :
    MemLp (X c u) 2 (law u) := by
  have hg : WeakGradient (sqrtDensity (densityOf u)) (rootGradient u) := by
    rw [sqrtDensity_exp]
    exact smooth_weak_gradient (smooth_root h.smooth)
  have hc : gradientCost (law u) (rootGradient u) ≠ ⊤ :=
    fun he => h.finite (by
      have hh : gradientCost (densityMeasure (densityOf u)) (rootGradient u) = ⊤ := he
      rw [hg.closedF_eq,hh,ENNReal.mul_top (by norm_num : (4:ℝ≥0∞) ≠ 0)])
  have hi := h.standard.component_mem hd (density_ac (densityOf u)) hg hc c
  rw [memLp_two_iff_integrable_sq (smooth_X c h.smooth).continuous.aestronglyMeasurable,
    law_integrable h.smooth]
  have hj := (memLp_two_iff_integrable_sq hi.aestronglyMeasurable).mp hi
  refine (hj.const_mul 4).congr (ae_of_all _ fun x => ?_)
  dsimp only [fieldComponent]
  rw [rootGradient_channel h.smooth,mul_pow,mul_pow,root_sq]
  ring

theorem grad (h : StaticHypotheses u) (i j k : Fin d) :
    MemLp (D k (rot i j u)) 2 (law u) := by
  rcases lt_trichotomy i j with hl|he|hl
  · exact h.mixed _ _ hl k
  · subst j
    rw [same_rot,show D k (fun _ : Space d => (0:ℝ)) = 0 from funext fun x => D_const k x 0]
    exact MemLp.zero
  rw [rot_flip j i,D_neg]
  exact (h.mixed _ _ hl k).neg

theorem inner_pair (h : StaticHypotheses u) {i j : Fin d} (hij : i < j) (k l : Fin d) :
    MemLp (rot i j (rot k l u)) 2 (law u) := by
  rcases lt_trichotomy k l with hl|he|hl
  · exact h.double i j hij k l hl
  · subst l
    rw [same_rot k,show rot i j (fun _ : Space d => (0:ℝ)) = 0 by
      ext x; simp only [rot,D_const,mul_zero,sub_zero,Pi.zero_apply]]
    exact MemLp.zero
  rw [rot_flip l k]
  have he : rot i j (fun x => -rot l k u x) = -(rot i j (rot l k u)) := by
    generalize rot l k u = w
    ext x
    simp only [rot,D_neg,Pi.neg_apply]
    ring
  rw [he]
  exact (h.double i j hij l k hl).neg

theorem rotations (h : StaticHypotheses u) (i j k l : Fin d) :
    MemLp (rot i j (rot k l u)) 2 (law u) := by
  rcases lt_trichotomy i j with hl|he|hl
  · exact h.inner_pair hl k l
  · subst j
    rw [same_rot]
    exact MemLp.zero
  rw [rot_flip j i]
  exact (h.inner_pair hl k l).neg

theorem regular (h : StaticHypotheses u) (hd : 2 ≤ d) : Regular u :=
  ⟨h.smooth,h.standard.velocity,fun i => h.channel hd (.inl i),h.hess,
    fun i j => h.channel hd (.inr (i,j)),h.grad,h.rotations⟩

theorem prepared (h : StaticHypotheses u) (hd : 2 ≤ d) : Prepared u :=
  ⟨h.smooth,h.standard.velocity,(h.regular hd).score,h.hess,(h.regular hd).spin,h.grad⟩

theorem production_eq (h : StaticHypotheses u) (hd : 2 ≤ d) :
    (closedD (densityOf u)).toReal = production u (diffusion u) (order d) := by
  let _ := h.standard.prob
  have hp : 0 ≤ production u (diffusion u) (order d) :=
    (h.prepared hd).production_nonneg hd h.standard.trace
  have hh : closedF (densityOf u) = ENNReal.ofReal (fisher u (diffusion u) (order d)) :=
    (h.prepared hd).closedF_exp hd h.standard
  have hm : mass (densityMeasure (densityOf u)) = 1 := h.standard.mass_one
  rw [closedD,hh,hm,one_pow,mul_one,← ENNReal.ofReal_sub _ (Nat.cast_nonneg _)]
  exact ENNReal.toReal_ofReal hp

theorem inequality (h : StaticHypotheses u) (hd : 2 ≤ d) (hs : d = 2 → PlanarSpectralEstimate) :
    phi u (diffusion u) (order d) + 2 * (closedD (densityOf u)).toReal ≤
      -(closedD (densityOf u)).toReal ^ 2 / (64*d) - imbalance (diffusion u) ^ 2 / 128 := by
  let _ := h.standard.prob
  rw [h.production_eq hd]
  exact (h.regular hd).estimate_with_remainder hd hs h.standard.trace

end StaticHypotheses

end
end Landau.Velocity
