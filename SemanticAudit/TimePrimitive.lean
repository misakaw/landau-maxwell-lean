module

public import SemanticAudit.Source
public import Landau.Paper
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

@[expose] public section

namespace Article

open MeasureTheory Set Filter
open scoped ContDiff Topology

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 800000

/-- A compactly supported time test annihilates the time derivative of a continuous primitive,
even when the primitive's density is only interval integrable. -/
theorem primitive_tests {F G : ℝ → ℝ} (hF : ContinuousOn F (Ici 0))
    (hG : ∀ b, 0 ≤ b → IntegrableOn G (Icc 0 b))
    (h : ∀ t, 0 ≤ t → F t - F 0 = ∫ u in Icc 0 t, G u)
    (η : ℝ → ℝ) (hη : TimeTest η) :
    IntegrableOn (fun t => deriv η t * F t + η t * G t) (Ici 0) ∧
      (∫ t in Ici 0, deriv η t * F t + η t * G t) = 0 := by
  obtain ⟨R, hRpos, hRbound⟩ := hη.2.1.isBounded.exists_pos_norm_le
  let b : ℝ := R + 1
  have hb : 0 < b := by dsimp [b]; linarith
  have hts_lt : ∀ t ∈ tsupport η, t < b := by
    intro t ht
    have htpos : 0 < t := hη.2.2 ht
    have htR : t ≤ R := by
      simpa [Real.norm_eq_abs, abs_of_pos htpos] using hRbound t ht
    dsimp [b]
    linarith
  have hη0 : η 0 = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hzero
    have hpos : 0 < (0 : ℝ) := hη.2.2 hzero
    exact (lt_irrefl 0) hpos
  have hηb : η b = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    exact (lt_irrefl b) (hts_lt b hmem)
  let primitive : ℝ → ℝ := fun t => ∫ u in (0 : ℝ)..t, G u
  have hGb : IntegrableOn G (Icc 0 b) := hG b hb.le
  have hGint : IntervalIntegrable G volume 0 b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hb.le).2 hGb
  have hprim_ac : AbsolutelyContinuousOnInterval primitive 0 b := by
    simpa [primitive] using
      hGint.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp [hb.le])
  have hprim_eq : ∀ t ∈ Icc 0 b, primitive t = F t - F 0 := by
    intro t ht
    have h0t : 0 ≤ t := ht.1
    calc
      primitive t = ∫ u in Icc 0 t, G u := by
        change (∫ u in (0 : ℝ)..t, G u) = ∫ u in Icc 0 t, G u
        calc
          (∫ u in (0 : ℝ)..t, G u) = ∫ u in Ioc 0 t, G u :=
            intervalIntegral.integral_of_le h0t
          _ = ∫ u in Icc 0 t, G u := (integral_Icc_eq_integral_Ioc).symm
      _ = F t - F 0 := (h t h0t).symm
  have hF_eq : Set.EqOn F (fun t => F 0 + primitive t) (Icc 0 b) := by
    intro t ht
    calc
      F t = F 0 + (F t - F 0) := by ring
      _ = F 0 + primitive t := by rw [← hprim_eq t ht]
  have hconst : AbsolutelyContinuousOnInterval (fun _ => F 0) 0 b := by
    change Tendsto (fun E : ℕ × (ℕ → ℝ × ℝ) =>
      ∑ i ∈ Finset.range E.1, dist (F 0) (F 0)) _ (𝓝 0)
    simpa using (tendsto_const_nhds : Tendsto (fun _ : ℕ × (ℕ → ℝ × ℝ) => (0 : ℝ)) _ (𝓝 0))
  have hFac : AbsolutelyContinuousOnInterval F 0 b := by
    apply (hconst.add hprim_ac).congr
    intro t ht
    exact (hF_eq (x := t) (by simpa [uIcc_of_le hb.le] using ht)).symm
  have hηdcont : Continuous (deriv η) := hη.1.continuous_deriv (by simp)
  have hηdcontOn : ContinuousOn (deriv η) (Icc (0 : ℝ) b) := hηdcont.continuousOn
  obtain ⟨C : ℝ, hC⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) b)).exists_bound_of_continuousOn
    hηdcontOn
  let Cnn : NNReal := ⟨max C (0 : ℝ), le_max_right C (0 : ℝ)⟩
  have hηlipIcc : LipschitzOnWith Cnn η (Icc 0 b) := by
    apply Convex.lipschitzOnWith_of_nnNorm_deriv_le
    · intro t ht
      exact (hη.1.differentiable (by simp)).differentiableAt
    · intro t ht
      apply_mod_cast (le_trans (hC t ht) (le_max_left C 0))
    · exact convex_Icc (0 : ℝ) b
  have hηlip : LipschitzOnWith Cnn η (uIcc 0 b) := by
    simpa [uIcc_of_le hb.le] using hηlipIcc
  have hηac : AbsolutelyContinuousOnInterval η 0 b := hηlip.absolutelyContinuousOnInterval
  have hderiv_ae : ∀ᵐ t, t ∈ Ioc 0 b → deriv F t = G t := by
    filter_upwards [hGint.ae_hasDerivAt_integral, volume.ae_ne b] with t ht htb
    intro htIoc
    have hP : HasDerivAt primitive (G t) t := by
      have hx : t ∈ uIcc (0 : ℝ) b := by
        rw [uIcc_of_le hb.le]
        exact ⟨le_of_lt htIoc.1, htIoc.2⟩
      simpa [primitive] using ht hx 0 (by simp [hb.le])
    have hQ : HasDerivAt (fun s => F 0 + primitive s) (G t) t := by
      convert (hasDerivAt_const t (F 0)).add hP using 1
      simp
    have hEq : (fun s => F s) =ᶠ[𝓝 t] (fun s => F 0 + primitive s) := by
      have htb' : t < b := lt_of_le_of_ne htIoc.2 htb
      filter_upwards [Icc_mem_nhds htIoc.1 htb'] with s hs
      exact hF_eq (x := s) hs
    exact hQ.congr_of_eventuallyEq hEq |>.deriv
  let integrand : ℝ → ℝ := fun t => deriv η t * F t + η t * G t
  have hηF_int : IntegrableOn (fun t => deriv η t * F t) (Icc 0 b) := by
    apply (hηdcont.continuousOn.mul (hF.mono Icc_subset_Ici_self)).integrableOn_compact
    exact isCompact_Icc
  have hηG_int : IntegrableOn (fun t => η t * G t) (Icc 0 b) := by
    simpa [mul_comm] using hGb.continuousOn_mul hη.1.continuous.continuousOn isCompact_Icc
  have hIcc_int : IntegrableOn integrand (Icc 0 b) := by
    exact hηF_int.add hηG_int
  have hIci_int : IntegrableOn integrand (Ici 0) :=
    hIcc_int.of_forall_sdiff_eq_zero measurableSet_Ici (by
      intro t ht
      have htnot : t ∉ tsupport η := by
        intro hmem
        have htb : t ≤ b := le_of_lt (hts_lt t hmem)
        exact ht.2 ⟨ht.1, htb⟩
      simp [integrand, image_eq_zero_of_notMem_tsupport htnot,
        deriv_of_notMem_tsupport htnot])
  have hIci_eq : (∫ t in Ici 0, integrand t) = ∫ t in Icc 0 b, integrand t := by
    have hzero : ∀ t ∈ Ici 0 \ Icc 0 b, integrand t = 0 := by
      intro t ht
      have htnot : t ∉ tsupport η := by
        intro hmem
        have htb : t ≤ b := le_of_lt (hts_lt t hmem)
        exact ht.2 ⟨ht.1, htb⟩
      simp [integrand, image_eq_zero_of_notMem_tsupport htnot,
        deriv_of_notMem_tsupport htnot]
    have hunion : Icc 0 b ∪ (Ici 0 \ Icc 0 b) = Ici 0 := by
      ext t
      simp only [Set.mem_union, Set.mem_sdiff, Set.mem_Icc, Set.mem_Ici]
      constructor
      · rintro (⟨h0t, _⟩ | ⟨h0t, _⟩) <;> exact h0t
      · intro h0t
        by_cases htb : t ≤ b
        · exact Or.inl ⟨h0t, htb⟩
        · exact Or.inr ⟨h0t, by simp [h0t, htb]⟩
    rw [← hunion]
    exact integral_union_eq_left_of_forall (measurableSet_Ici.diff measurableSet_Icc) hzero
  have hparts :
      (∫ t in (0 : ℝ)..b, deriv η t * F t + η t * deriv F t) = 0 := by
    rw [AbsolutelyContinuousOnInterval.integral_deriv_mul_eq_sub hηac hFac]
    simp [hη0, hηb]
  have hpartsG :
      (∫ t in (0 : ℝ)..b, integrand t) = 0 := by
    have hEq : ∀ᵐ t, t ∈ uIoc (0 : ℝ) b →
        integrand t = deriv η t * F t + η t * deriv F t := by
      filter_upwards [hderiv_ae] with t ht
      intro htIoc
      have htIoc' : t ∈ Ioc (0 : ℝ) b := by
        simpa [uIoc_of_le hb.le] using htIoc
      simp [integrand, ht htIoc']
    rw [intervalIntegral.integral_congr_ae hEq, hparts]
  refine ⟨hIci_int, ?_⟩
  rw [hIci_eq]
  calc
    (∫ t in Icc (0 : ℝ) b, integrand t) = ∫ t in Ioc (0 : ℝ) b, integrand t :=
      integral_Icc_eq_integral_Ioc
    _ = ∫ t in (0 : ℝ)..b, integrand t := (intervalIntegral.integral_of_le hb.le).symm
    _ = 0 := hpartsG

end
end Article
