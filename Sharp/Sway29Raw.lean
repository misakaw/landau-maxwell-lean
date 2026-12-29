module
public import Sharp.Sway29Frame
public import Sharp.Sway29Values
public import Sharp.Flex29UniformActionBounds
public import Sharp.Flex29GaussianCompatibility
public import Sharp.Flex29GaussianUniform
public import Sharp.Flex29GaussianChartSpeed
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped Matrix ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Flex
variable {d : ℕ}

private theorem frame_compact_scalar_boundD {ι : Type*} [Fintype ι]
    [TopologicalSpace ι] [DiscreteTopology ι] {K : Set ℝ}
    (hK : IsCompact K) (hKn : K.Nonempty) (f : ℝ → ι → ℝ)
    (hf : ∀ i, ContinuousOn (fun t => f t i) K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ K, ∀ i, |f t i| ≤ C := by
  classical
  by_cases hi : IsEmpty ι
  · refine ⟨0, le_rfl, ?_⟩
    intro t ht i
    exact isEmptyElim i
  · let domain : Set (ℝ × ι) := K ×ˢ Set.univ
    have hdom : IsCompact domain := by dsimp [domain]; exact hK.prod isCompact_univ
    have hne : domain.Nonempty := by
      obtain ⟨t, ht⟩ := hKn
      obtain ⟨i⟩ := not_isEmpty_iff.mp hi
      exact ⟨(t,i), ht, by simp⟩
    have hc : ContinuousOn (fun p : ℝ × ι => |f p.1 p.2|) domain := by
      apply continuousOn_prod_of_discrete_right.mpr
      intro i
      simpa [domain, Function.comp_def] using (hf i).abs
    obtain ⟨p,hp,hmax⟩ := hdom.exists_isMaxOn hne hc
    refine ⟨|f p.1 p.2|, abs_nonneg _, ?_⟩
    intro t ht i
    change ∀ x ∈ domain, |f x.1 x.2| ≤ |f p.1 p.2| at hmax
    exact hmax (t,i) (by simp [domain,ht])

theorem gaussian_scoreQuadratic_D_uniform_growthD {n : ℕ} {K : Set ℝ}
    (hK : IsCompact K) (hKn : K.Nonempty)
    (Q : ℝ → Fin n → (Mat d)) (Y : ℝ → Fin n → Space d)
    (V : ℝ → Fin n → Space d) (P : ℝ → Fin n → (Mat d))
    (hQ : ∀ i, ContinuousOn (fun q => Q q i) K)
    (hY : ∀ i, ContinuousOn (fun q => Y q i) K)
    (hV : ∀ i, ContinuousOn (fun q => V q i) K)
    (hP : ∀ i, ContinuousOn (fun q => P q i) K)
    (hPsymm : ∀ q ∈ K, ∀ i, (P q i).IsSymm)
    (hpos : ∀ q ∈ K, ∀ i, (Q q i).PosDef) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q ∈ K, ∀ i j X,
      |D j (fun Z => Flex.scoreQuadratic (Q q i) (Y q i)
        (V q i) (P q i) Z) X| ≤ C*(1+r2 X) := by
  obtain ⟨I,hI,hInv⟩ := covariance_inverse_entry_uniform_boundD hK hKn Q hQ hpos
  let vf : ℝ → Fin n × Fin d → ℝ := fun q p => V q p.1 p.2
  have hvf : ∀ p, ContinuousOn (fun q => vf q p) K := by
    intro p
    rcases p with ⟨i,j⟩
    exact continuousOn_pi.1 (hV i) j
  obtain ⟨MV,hMV,hVb⟩ := frame_compact_scalar_boundD hK hKn vf hvf
  let pf : ℝ → Fin n × Fin d × Fin d → ℝ :=
    fun q p => P q p.1 p.2.1 p.2.2
  have hpf : ∀ p, ContinuousOn (fun q => pf q p) K := by
    intro p
    rcases p with ⟨i,j,k⟩
    exact continuousOn_pi.1 (continuousOn_pi.1 (hP i) j) k
  obtain ⟨MP,hMP,hPb⟩ := frame_compact_scalar_boundD hK hKn pf hpf
  obtain ⟨CS,hCS,hScore⟩ := gaussianChart_score_uniform_growthD
    hK hKn Q Y hQ hY hpos (0 : Space d) 0
  let CD : ℝ := (d:ℝ)*I*MV + (d:ℝ)^2*I*MP*CS
  have hCD : 0 ≤ CD := by dsimp [CD]; positivity
  refine ⟨CD,hCD,fun q hq i j X => ?_⟩
  have hQscore := hScore q hq i X
  have hsc (k : Fin d) :
      |Flex.score (Q q i) (Y q i) X k| ≤ CS*(1+r2 X) := by
    have hchart : diagonalChartD (0 : Space d) 0 q X = X := by
      ext l
      simp [diagonalChartD]
    simpa [chartScoreD, gaussianScoreFamilyD, diagonalChartD, hchart] using hQscore k
  have hformula := gaussianScoreQuadratic_D (hpos q hq i) (hPsymm q hq i)
    (Y q i) (V q i) X j
  rw [hformula]
  have hfirst : |((Q q i)⁻¹ *ᵥ V q i) j| ≤ (d:ℝ)*I*MV := by
    rw [show ((Q q i)⁻¹ *ᵥ V q i) j =
      ∑ k : Fin d, ((Q q i)⁻¹ j k)*(V q i k) by simp [Matrix.mulVec,dotProduct]]
    calc
      _ ≤ ∑ k : Fin d, |((Q q i)⁻¹ j k)*(V q i k)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k : Fin d, I*MV := by
        apply Finset.sum_le_sum
        intro k hk
        rw [abs_mul]
        exact mul_le_mul (hInv q hq i j k) (hVb q hq (i,k))
          (abs_nonneg _) hI
      _ = (d:ℝ)*I*MV := by simp only [Finset.sum_const,Finset.card_fin,nsmul_eq_mul]; ring
  have hsecond : |((Q q i)⁻¹ *ᵥ (P q i *ᵥ Flex.score (Q q i) (Y q i) X)) j| ≤
      (d:ℝ)^2*I*MP*CS*(1+r2 X) := by
    rw [show ((Q q i)⁻¹ *ᵥ (P q i *ᵥ Flex.score (Q q i) (Y q i) X)) j =
      ∑ k : Fin d, ∑ l : Fin d,
        ((Q q i)⁻¹ j k)*(P q i k l)*(Flex.score (Q q i) (Y q i) X l) by
          simp [Matrix.mulVec,dotProduct,Finset.mul_sum, mul_assoc]]
    calc
      _ ≤ ∑ k : Fin d, |∑ l : Fin d,
          ((Q q i)⁻¹ j k)*(P q i k l)*(Flex.score (Q q i) (Y q i) X l)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k : Fin d, ∑ l : Fin d,
          |((Q q i)⁻¹ j k)*(P q i k l)*(Flex.score (Q q i) (Y q i) X l)| := by
            apply Finset.sum_le_sum
            intro k hk
            exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k : Fin d, ∑ l : Fin d, I*MP*(CS*(1+r2 X)) := by
        apply Finset.sum_le_sum
        intro k hk
        apply Finset.sum_le_sum
        intro l hl
        rw [abs_mul, abs_mul]
        calc
          (abs (((Q q i)⁻¹ j k))*abs (P q i k l))*
              abs (Flex.score (Q q i) (Y q i) X l) ≤
              (I*MP)*abs (Flex.score (Q q i) (Y q i) X l) := by
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul (hInv q hq i j k) (hPb q hq (i,k,l))
                    (abs_nonneg _) hI) (abs_nonneg _)
          _ ≤ (I*MP)*(CS*(1+r2 X)) :=
                mul_le_mul_of_nonneg_left (hsc l) (by positivity)
          _ = I*MP*(CS*(1+r2 X)) := by ring
      _ = (d:ℝ)^2*I*MP*CS*(1+r2 X) := by simp only [Finset.sum_const,Finset.card_fin,nsmul_eq_mul]; ring
  have hbase : 1 ≤ 1+r2 X := by have := r2_nonneg X; linarith
  have htotal : |((Q q i)⁻¹ *ᵥ V q i +
      (Q q i)⁻¹ *ᵥ (P q i *ᵥ Flex.score (Q q i) (Y q i) X)) j| ≤
      CD*(1+r2 X) := by
    calc
      _ ≤ (d:ℝ)*I*MV + (d:ℝ)^2*I*MP*CS*(1+r2 X) := by
        calc
          _ ≤ |((Q q i)⁻¹ *ᵥ V q i) j| +
              |((Q q i)⁻¹ *ᵥ (P q i *ᵥ Flex.score (Q q i) (Y q i) X)) j| :=
                abs_add_le _ _
          _ ≤ (d:ℝ)*I*MV + (d:ℝ)^2*I*MP*CS*(1+r2 X) := add_le_add hfirst hsecond
      _ ≤ ((d:ℝ)*I*MV+(d:ℝ)^2*I*MP*CS)*(1+r2 X) := by
        have hx := r2_nonneg X
        nlinarith [mul_nonneg (show 0 ≤ (d:ℝ)*I*MV by positivity) (sub_nonneg.mpr hbase)]
  exact htotal

theorem raw_differential
    {n : ℕ} {w : Fin n → ℝ} {C P : ℝ → Fin n → (Mat d)}
    {Y V H D : ℝ → Fin n → Space d} {u : ℝ}
    (h : ∀ᶠ q in 𝓝 u,
      Sway.FrameAt w (0 : Space d) C P Y V H D q) :
    HasDerivAt (fun z => Sway.action w (C z) (Y z) (H z))
      (Sway.action w (C u) (Y u) (D u) +
        Sway.feedback w (C u) (Y u) (H u) (V u) (P u)) u := by
  classical
  obtain ⟨ε,hε,hframe⟩ := Sway.frame_interval h
  let K : Set ℝ := Set.Icc (u-ε) (u+ε)
  have hK : IsCompact K := by dsimp [K]; exact isCompact_Icc
  have hKn : K.Nonempty := ⟨u, by dsimp [K]; constructor <;> linarith⟩
  have hQ : ∀ i, ContinuousOn (fun q => C q i) K := by
    intro i
    apply continuousOn_pi.mpr
    intro j
    apply continuousOn_pi.mpr
    intro k q hq
    exact (hframe q (by simpa [K] using hq)).cont_cov i j k |>.continuousWithinAt
  have hYc : ∀ i, ContinuousOn (fun q => Y q i) K := by
    intro i
    apply continuousOn_pi.mpr
    intro j q hq
    exact (hframe q (by simpa [K] using hq)).cont_mean i j |>.continuousWithinAt
  have hPc : ∀ i, ContinuousOn (fun q => P q i) K := by
    intro i
    apply continuousOn_pi.mpr
    intro j
    apply continuousOn_pi.mpr
    intro k q hq
    exact (hframe q (by simpa [K] using hq)).dcov i j k |>.continuousWithinAt
  have hVc : ∀ i, ContinuousOn (fun q => V q i) K := by
    intro i
    apply continuousOn_pi.mpr
    intro j q hq
    exact (hframe q (by simpa [K] using hq)).dmean i j |>.continuousWithinAt
  have hDc : ∀ i, ContinuousOn (fun q => D q i) K := by
    intro i
    apply continuousOn_pi.mpr
    intro j q hq
    exact (hframe q (by simpa [K] using hq)).dtest i j |>.continuousWithinAt
  let R : ℝ → Fin n → Space d → ℝ := fun q i X => Flex.normal (C q i) (Y q i) X
  let S : ℝ → Fin n → Space d → Space d := fun q i X => Flex.score (C q i) (Y q i) X
  let T : ℝ → Fin n → Space d → ℝ := fun q i X =>
    Flex.scoreQuadratic (C q i) (Y q i) (V q i) (P q i) X
  have hpos : ∀ q ∈ K, ∀ i, (C q i).PosDef := by
    intro q hq i
    exact (hframe q (by simpa [K] using hq)).proper.spd i
  have hPsymm : ∀ q ∈ K, ∀ i, (P q i).IsSymm := by
    intro q hq i
    exact (hframe q (by simpa [K] using hq)).symm i
  have hregK : ∀ q ∈ K, Regular w (R q) (S q) (T q) := by
    intro q hq
    have hf := hframe q (by simpa [K] using hq)
    exact hf.proper.tang_regular (Y q) (V q) hf.symm
  have hreg : ∀ᶠ q in 𝓝 u, Regular w (R q) (S q) (T q) :=
    h.mono fun q hf => hf.proper.tang_regular (Y q) (V q) hf.symm
  have hRenv : UniformGaussianEnvelopeD K R := by
    have hraw := gaussianChart_uniformEnvelopeD hK hKn C Y hQ hYc hpos
      (0 : Space d) u 1 (by norm_num) (by intro q hq j; norm_num)
    have hzero (q : ℝ) (X : Space d) : diagonalChartD (0 : Space d) u q X = X := by
      ext k
      simp [diagonalChartD]
    have heq : (fun q i X => chartDensityD (gaussianFamilyD C Y) 0 u q i X) = R := by
      funext q i X
      simp [R, chartDensityD, gaussianFamilyD, diagonalJacobianD, hzero]
    rw [← heq]
    exact hraw
  obtain ⟨CS,hCS,hSraw⟩ := gaussianChart_score_uniform_growthD hK hKn
    C Y hQ hYc hpos (0 : Space d) u
  have hSbound : ∀ q ∈ K, ∀ i X j, |S q i X j| ≤ CS*(1+r2 X) := by
    intro q hq i X j
    have hchart := hSraw q hq i X j
    have hzero : diagonalChartD (0 : Space d) u q X = X := by
      ext k
      simp [diagonalChartD]
    simpa [S, chartScoreD, gaussianScoreFamilyD, hzero] using hchart
  obtain ⟨CT,hCT,hTraw⟩ := gaussianFamily_speed_uniform_growthD hK hKn
    C P Y V hQ hYc hPc hVc hpos
  have hTbound : ∀ q ∈ K, ∀ i X, |T q i X| ≤ CT*(1+r2 X)^2 := by
    intro q hq i X
    simpa [T, gaussianFamilyPathSpeedD] using hTraw q hq i X
  obtain ⟨CD,hCD,hDTbound⟩ := gaussian_scoreQuadratic_D_uniform_growthD
    hK hKn C Y V P hQ hYc hVc hPc hPsymm hpos
  obtain ⟨CH,hCH,hHbound⟩ := frame_compact_scalar_boundD hK hKn
    (fun (q : ℝ) (p : Fin n × Fin d) => H q p.1 p.2) (fun p => by
      rcases p with ⟨i,j⟩
      intro q hq
      exact (hframe q (by simpa [K] using hq)).cont_test i j |>.continuousWithinAt)
  obtain ⟨CDD,hCDD,hDbound⟩ := frame_compact_scalar_boundD hK hKn
    (fun (q : ℝ) (p : Fin n × Fin d) => D q p.1 p.2) (fun p => by
      rcases p with ⟨i,j⟩
      intro q hq
      exact (hframe q (by simpa [K] using hq)).dtest i j |>.continuousWithinAt)
  have hpoly := actionPolynomialBounds3_of_componentBounds w R H D S T K
    CS CT CD CH CDD hregK hCS hCT hCD hCH hCDD
    (fun q hq i j X => hSbound q hq i X j) hTbound hDTbound
    (fun q hq i j => hHbound q hq (i,j))
    (fun q hq i j => hDbound q hq (i,j))
  have hp : ∀ᶠ q in 𝓝 u, ∀ X,
      HasDerivAt (fun r => scorePointwiseD w R H S r X)
        (scoreDerivativePointwiseD w R H D S T
          (fun z X => gradD (AngleMix.posterior w (R z) (T z)) X) q X) q := by
    filter_upwards [h] with q hq
    intro X
    have hQd (i : Fin n) : Flex.HasMatDerivAt (fun z => C z i) (P q i) q := by
      intro j k
      simpa [Sway.boostMat] using hq.cov i j k
    have hYd (i : Fin n) : Flex.HasPointDerivAt (fun z => Y z i) (V q i) q := by
      intro j
      simpa [Sway.boostVec] using hq.mean i j
    have hHd (i : Fin n) : Flex.HasPointDerivAt (fun z => H z i) (D q i) q := by
      intro j
      simpa [Sway.boostVec] using hq.test i j
    have htimeR (i : Fin n) : HasDerivAt (fun z => R z i X) (R q i X*T q i X) q := by
      have hraw := Flex.normal_hasDerivAt (fun z => C z i) (fun z => Y z i)
        (P q i) (V q i) X q (hQd i) (hYd i) (hq.proper.spd i)
      exact hraw.congr_deriv (by
        simp only [R, T, Flex.scoreQuadratic]
        rw [Flex.vdot_comm (V q i) (Flex.score (C q i) (Y q i) X)])
    have hregq : Regular w (R q) (S q) (T q) :=
      hq.proper.tang_regular (Y q) (V q) hq.symm
    have htimeS (j : Fin d) : HasDerivAt
        (fun z => observedNegativeScoreD w (R z) (S z) X j)
        (Landau.Velocity.D j (AngleMix.posterior w (R q) (T q)) X) q := by
      exact gaussianObservedScore_hasDerivAtD w C Y (P q) (V q) q X j
        hregq (fun i => hQd i) (fun i k => hYd i k) hq.proper.spd hq.symm
    have hVd (i : Fin n) : HasDerivAt (fun z => H z i) (D q i) q :=
      hasDerivAt_pi.mpr (hHd i)
    exact scorePointwise3_hasDerivAt_of_components w R H D S T
      (fun z X => gradD (AngleMix.posterior w (R z) (T z)) X) q X
      htimeR hVd htimeS
  have hderiv := scoreRepresentation_hasDeriv_of_uniformBoundsD w R H D S T
    (u-ε) (u+ε) u hreg hp hRenv hpoly.1 hpoly.2.1 hpoly.2.2
    (by constructor <;> linarith)
  have hfun : (fun z => Sway.action w (C z) (Y z) (H z)) =
      scoreRepresentationD w R H S := by funext z; rfl
  have hvalue : mixedScoreValueD w R H D S T u =
      Sway.action w (C u) (Y u) (D u) +
        Sway.feedback w (C u) (Y u) (H u) (V u) (P u) := by
    have htang : Sway.tang (C u) (Y u) (V u) (P u) = T u := by
      funext i X
      rfl
    change ((∫ X, firstTermD w (R u) (D u) (S u) X) +
        (∫ X, secondTermD w (R u) (H u) (S u) (T u) X) +
        (∫ X, thirdTermD w (R u) (H u) (S u) (T u) X)) =
      (∫ X, firstTermD w (Sway.kernel (C u) (Y u)) (D u)
        (Sway.field (C u) (Y u)) X) +
      ((∫ X, secondTermD w (Sway.kernel (C u) (Y u)) (H u)
        (Sway.field (C u) (Y u)) (Sway.tang (C u) (Y u) (V u) (P u)) X) +
       (∫ X, thirdTermD w (Sway.kernel (C u) (Y u)) (H u)
        (Sway.field (C u) (Y u)) (Sway.tang (C u) (Y u) (V u) (P u)) X))
    rw [show Sway.kernel (C u) (Y u) = R u by rfl,
      show Sway.field (C u) (Y u) = S u by rfl, htang]
    ring
  exact (hderiv.congr_deriv hvalue).congr_of_eventuallyEq
    (Eventually.of_forall fun z => congrFun hfun z)

end Flex
end
end Landau.Sharp
