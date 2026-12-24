module

public import SemanticAudit.FromPDE
public import SemanticAudit.Infinite

@[expose] public section

/-! Negative control for an unqualified extension of the logarithmic formula to discontinuous initial data. -/

namespace Article
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

open Landau

variable {d : ℕ} {f : ℝ → V d → ℝ} {f₀ h k : V d → ℝ} {g : V d → V d}
  {s t m : ℝ}

/-- Deliberately *omit* the domain condition of (2). At the points carrying
weight, the logarithmic factors are locally constant. This is a negative
control for evaluating the raw expression outside its classical domain. -/
theorem raw_zero_of_flat
    (hf : ∀ x, h x ≠ 0 → h =ᶠ[𝓝 x] (fun _ => h x)) : TabaryD h = 0 := by
  unfold TabaryD
  suffices hei : (fun z : V d × V d => ENNReal.ofReal
      ((∑ i, ∑ j, a (z.1-z.2) i j *
        (pairGradient h z.1 z.2 i * pairGradient h z.1 z.2 j)) * h z.1 * h z.2)) = 0 by
    rw [hei]
    change _ * (∫⁻ _ : V d × V d, (0:ℝ≥0∞)) = 0
    simp
  funext z
  obtain ⟨v,w⟩ := z
  by_cases hv : h v = 0
  · simp [hv]
  by_cases hw : h w = 0
  · simp [hw]
  have he₁ : (fun x => Real.log (h x * h w)) =ᶠ[𝓝 v] (fun _ => Real.log (h v * h w)) := by
    filter_upwards [hf v hv] with x hx
    exact congrArg (fun q => Real.log (q * h w)) hx
  have he₂ : (fun x => Real.log (h v * h x)) =ᶠ[𝓝 w] (fun _ => Real.log (h v * h w)) := by
    filter_upwards [hf w hw] with x hx
    exact congrArg (fun q => Real.log (h v * q)) hx
  have hz (i : Fin d) : pairGradient h v w i = 0 := by
    simp [pairGradient, derivAt, he₁.fderiv_eq (𝕜 := ℝ), he₂.fderiv_eq (𝕜 := ℝ)]
  simp [hz]

/-- A uniform cube, translated, rotated and rescaled to satisfy exactly (5).
No values on an exceptional dense set are being engineered. -/
theorem cube_mismatch (hd : 2 ≤ d) :
    ∃ P : Velocity.Similarity d, let h := P.density 1 (Paper.uniformCube d 1)
      Admissible h ∧ Normalized h ∧ TabaryD h = 0 ∧ Dcl h = ⊤ := by
  let ρ := Paper.uniformCube d 1
  obtain ⟨ha,hm,_,hInf⟩ := Paper.cube_start hd zero_lt_one
  have ha' : Admissible ρ := admissible_iff.mpr ha
  let S := Metric.ball (0 : V d) 1
  have hρ : Velocity.Density ρ := by
    refine ⟨ha'.2.1,fun x => ?_⟩
    change 0 ≤ S.indicator (fun _ => 1 / volume.real S) x
    exact indicator_nonneg (fun _ _ => div_nonneg zero_le_one ENNReal.toReal_nonneg) _
  have hunit : Velocity.mass (Velocity.densityMeasure ρ) = 1 := hρ.mass_eq.trans hm
  have hTop : Velocity.closedD ρ = ⊤ :=
    (Dcl_eq_closed ha').symm.trans ((Dcl_eq ha').trans hInf)
  obtain ⟨P,hP⟩ := hρ.normalization hd (slice ha').second (hunit.symm ▸ zero_lt_one)
  rw [hunit, inv_one, ← P.density_image zero_lt_one] at hP
  let h := P.density 1 ρ
  have hh : Velocity.Density h := P.density_valid zero_lt_one hρ
  have hs : Velocity.JQHL.Slice h :=
    ⟨ae_of_all _ hh.nonneg,hh.integrable,hh.integrable_iff.mp hP.toSecondMoments.total.integrable⟩
  have hh' : Admissible h := admissible_iff.mpr (Paper.admissible_iff.mpr hs)
  refine ⟨P,hh',standard_normalized_density hh hP,raw_zero_of_flat ?_,?_⟩
  · intro x hx
    have hin : P.symm.act x ∈ S := by
      by_contra ho
      apply hx
      change 1 * P.jac * S.indicator (fun _ => 1 / volume.real S) (P.symm.act x) = 0
      rw [indicator_of_notMem ho, mul_zero]
    have he : ∀ᶠ y in 𝓝 x, P.symm.act y ∈ S :=
      P.symm.continuous.continuousAt.eventually (Metric.isOpen_ball.mem_nhds hin)
    filter_upwards [he] with y hy
    change 1 * P.jac * S.indicator (fun _ => 1 / volume.real S) (P.symm.act y) =
      1 * P.jac * S.indicator (fun _ => 1 / volume.real S) (P.symm.act x)
    rw [indicator_of_mem hy,indicator_of_mem hin]
  · change Dcl h = ⊤
    rw [Dcl_eq_closed hh']
    unfold h
    rw [P.closedD_image zero_lt_one hρ,hTop,ENNReal.ofReal_one,one_pow,one_mul]

/-- An actual normalized solution for which a naive unrestricted use of (2)
on the initial representative would give a false assertion for all small t>0.
The extra argument is instantiated by the independent existence/uniqueness proof. -/
theorem naive_estimate_false_of_realization (hs : SameSolutions) (hd : 2 ≤ d) :
    ∃ U G : ℝ → V d → ℝ, Admissible (U 0) ∧ Normalized (U 0) ∧ TabaryCauchy U G (U 0) ∧
      TabaryD (U 0) = 0 ∧ Dcl (U 0) = ⊤ ∧
      (∀ t : ℝ, 0 < t → TabaryD (U t) ≠ ⊤) ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ α : ℝ,
        TabaryD (U 0) * ENNReal.ofReal (Real.exp (-α*t)) < TabaryD (U t) := by
  obtain ⟨P,hP⟩ := cube_mismatch hd
  let f₀ := P.density 1 (Paper.uniformCube d 1)
  obtain ⟨ha,hn,hzero,htop⟩ := hP
  obtain ⟨U,G,hc,hinit,hpos,_,_⟩ := hs d hd f₀ ha hn
  have hlim := hc.trace_dissipation hd (hn.1.symm ▸ zero_lt_one)
  rw [htop] at hlim
  refine ⟨U,G,?_⟩
  rw [hinit]
  refine ⟨ha,hn,hc,hzero,htop,fun t ht => (hpos t ht).2.2.1,?_⟩
  filter_upwards [hlim.eventually (lt_mem_nhds ENNReal.zero_lt_top)] with t ht
  intro α
  change TabaryD (P.density 1 (Paper.uniformCube d 1)) * _ < _
  rw [hzero,zero_mul]
  exact ht

end
end Article
