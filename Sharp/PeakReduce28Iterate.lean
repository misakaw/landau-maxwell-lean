module
public import Sharp.PeakReduce28
public import Sharp.TagSupport
public import Sharp.ScaledDual
public import Sharp.PeakSample28
public import Sharp.PeakAttain28
public import Sharp.PeakOriginal28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

universe u v

theorem sum_subtype_eq_of_zero_off
    {α : Type u} {G : Type v} [Fintype α] [AddCommMonoid G]
    (P : α → Prop) [DecidablePred P] (f : α → G)
    (hzero : ∀ i, ¬ P i → f i = 0) :
    (∑ i : {i // P i}, f i.val) = ∑ i, f i := by
  classical
  let e : {i // P i} ≃ {i // i ∈ Finset.univ.filter P} := {
    toFun := fun i => ⟨i.val, by simp [i.property]⟩
    invFun := fun i => ⟨i.val, (Finset.mem_filter.mp i.property).2⟩
    left_inv := by intro i; cases i; rfl
    right_inv := by intro i; cases i; rfl }
  calc
    (∑ i : {i // P i}, f i.val) = ∑ i : {i // i ∈ Finset.univ.filter P}, f i.val := by
      exact Fintype.sum_equiv e _ _ (fun _ => rfl)
    _ = ∑ i ∈ Finset.univ.filter P, f i := by
      exact (Finset.sum_subtype (Finset.univ.filter P)
        (p := fun i => i ∈ Finset.univ.filter P) (fun _ => Iff.rfl) f).symm
    _ = ∑ i, f i := by
      rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := P)]
      have hz : ∑ i ∈ Finset.univ.filter (fun i => ¬ P i), f i = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        exact hzero i (Finset.mem_filter.mp hi).2
      rw [hz, add_zero]
/-- Finite-dimensional weight elimination iterated to the exact rank bound. -/
theorem reduce_weights_iterated
    {ι : Type u} {E : Type v} [Fintype ι]
    [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (v : ι → E) (F : ι → ℝ) (w : ι → ℝ)
    (hw : ∀ i, 0 < w i) (hw1 : ∑ i, w i = 1)
    (L : E →ₗ[ℝ] ℝ) (hL : ∀ i, L (v i) = 1) :
    ∃ w' : ι → ℝ,
      (∀ i, 0 ≤ w' i) ∧ ∑ i, w' i = 1 ∧
      (∑ i, w' i • v i) = ∑ i, w i • v i ∧
      (∑ i, w' i * F i) ≥ ∑ i, w i * F i ∧
      Fintype.card {i // 0 < w' i} ≤ Module.finrank ℝ E := by
  classical
  let P : ℕ → Prop := fun n => ∀ (α : Type u) [Fintype α]
    (v : α → E) (F : α → ℝ) (w : α → ℝ)
    (hw : ∀ i, 0 < w i) (hw1 : ∑ i, w i = 1)
    (L : E →ₗ[ℝ] ℝ) (hL : ∀ i, L (v i) = 1),
    Fintype.card α = n →
    ∃ w' : α → ℝ,
      (∀ i, 0 ≤ w' i) ∧ ∑ i, w' i = 1 ∧
      (∑ i, w' i • v i) = ∑ i, w i • v i ∧
      (∑ i, w' i * F i) ≥ ∑ i, w i * F i ∧
      Fintype.card {i // 0 < w' i} ≤ Module.finrank ℝ E
  have hP : ∀ n, P n := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro α instα v F w hw hw1 L hL hcard
      letI : Fintype α := instα
      by_cases hsmall : Fintype.card α ≤ Module.finrank ℝ E
      · refine ⟨w, fun i => (hw i).le, hw1, rfl, le_rfl, ?_⟩
        simpa [hw] using hsmall
      · have hlarge : Module.finrank ℝ E < Fintype.card α := lt_of_not_ge hsmall
        have hdimpos : 0 < Module.finrank ℝ E := by
          have hα : Nonempty α := Fintype.card_pos_iff.mp (by omega)
          obtain ⟨i⟩ := hα
          have hv : v i ≠ 0 := by
            intro hz
            have hh := hL i
            rw [hz, map_zero] at hh
            norm_num at hh
          exact Module.finrank_pos_iff.mpr ⟨0, v i, Ne.symm hv⟩
        have hαcard : 1 < Fintype.card α := by omega
        letI : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp hαcard
        obtain ⟨u, hu0, hu1, huv, huF, hj⟩ :=
          reduce_weights_with_linear_objective v F w hw hw1 L hL hlarge
        let S : Finset α := Finset.univ.filter fun i => 0 < u i
        have hSsub : S.card < Fintype.card α := by
          obtain ⟨j, hj0⟩ := hj
          have hjS : j ∉ S := by simp [S, hj0]
          apply Finset.card_lt_card
          refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩
          intro heq
          exact hjS (heq ▸ Finset.mem_univ j)
        let vS : {i // 0 < u i} → E := fun i => v i
        let FS : {i // 0 < u i} → ℝ := fun i => F i
        let wS : {i // 0 < u i} → ℝ := fun i => u i
        have hwS : ∀ i, 0 < wS i := fun i => by simpa [wS] using i.property
        have hu_zero : ∀ i, ¬ 0 < u i → u i = 0 := by
          intro i hi
          have hu_le : u i ≤ 0 := le_of_not_gt (by simpa [gt_iff_lt] using hi)
          exact le_antisymm hu_le (hu0 i)
        have hwS1 : ∑ i, wS i = 1 := by
          change (∑ i : {i // 0 < u i}, u i) = 1
          rw [sum_subtype_eq_of_zero_off (fun i => 0 < u i) (fun i => u i)
            (fun i hi => hu_zero i hi)]
          exact hu1
        have hcardS : Fintype.card {i // 0 < u i} < n := by
          have hcardPos : Fintype.card {i // 0 < u i} = S.card := by
            let e : {i // 0 < u i} ≃ ↥S := by
              refine Equiv.ofBijective ?_ ?_
              · intro i
                exact ⟨i.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.property⟩⟩
              · constructor
                · intro a b h
                  apply Subtype.ext
                  exact congrArg (fun x : ↥S => x.val) h
                · intro b
                  refine ⟨⟨b.val, ?_⟩, ?_⟩
                  · exact (Finset.mem_filter.mp b.property).2
                  · rfl
            calc
              Fintype.card {i // 0 < u i} = Fintype.card ↥S := Fintype.card_congr e
              _ = S.card := Fintype.card_coe S
          rw [hcardPos]
          exact hSsub.trans_eq hcard
        obtain ⟨uS, huS0, huS1, huSv, huSF, hbound⟩ :=
          ih (Fintype.card {i // 0 < u i}) hcardS {i // 0 < u i} vS FS wS hwS hwS1 L
            (fun i => hL i) rfl
        let u' : α → ℝ := fun i => if hi : 0 < u i then uS ⟨i, hi⟩ else 0
        refine ⟨u', ?_, ?_, ?_, ?_, ?_⟩
        · intro i
          by_cases hi : 0 < u i
          · simpa [u', hi] using huS0 ⟨i, hi⟩
          · simp [u', hi]
        · rw [← huS1]
          calc
            (∑ i, u' i) = ∑ i : {i // 0 < u i}, u' i :=
              (sum_subtype_eq_of_zero_off (fun i => 0 < u i)
                (fun i => u' i) (by intro i hi; simp [u', hi])).symm
            _ = ∑ i : {i // 0 < u i}, uS i := by
              apply Finset.sum_congr rfl
              intro i hi
              dsimp [u']
              rw [dite_eq_left i.property]
        ·
          calc
            (∑ i, u' i • v i) = ∑ i : {i // 0 < u i}, u' i • vS i := by
              exact (sum_subtype_eq_of_zero_off (fun i => 0 < u i)
                (fun i => u' i • v i)
                (by intro i hi; simp [u', hu_zero i hi])).symm
            _ = ∑ i : {i // 0 < u i}, uS i • vS i := by
              apply Finset.sum_congr rfl
              intro i hi
              dsimp [u']
              rw [dite_eq_left i.property]
            _ = ∑ i : {i // 0 < u i}, wS i • vS i := huSv
            _ = ∑ i, u i • v i := sum_subtype_eq_of_zero_off (fun i => 0 < u i)
              (fun i => u i • v i) (by intro i hi; simp [hu_zero i hi])
            _ = ∑ i, w i • v i := huv
        ·
          calc
            (∑ i, u' i * F i) = ∑ i : {i // 0 < u i}, u' i * FS i := by
              exact (sum_subtype_eq_of_zero_off (fun i => 0 < u i)
                (fun i => u' i * F i)
                (by intro i hi; simp [u', hu_zero i hi])).symm
            _ = ∑ i : {i // 0 < u i}, uS i * FS i := by
              apply Finset.sum_congr rfl
              intro i hi
              dsimp [u']
              rw [dite_eq_left i.property]
            _ ≥ ∑ i : {i // 0 < u i}, wS i * FS i := huSF
            _ = ∑ i, u i * F i := sum_subtype_eq_of_zero_off (fun i => 0 < u i)
              (fun i => u i * F i) (by intro i hi; simp [hu_zero i hi])
            _ ≥ ∑ i, w i * F i := huF
        · calc
            Fintype.card {i // 0 < u' i} = Fintype.card {i : {i // 0 < u i} // 0 < uS i} := by
              apply Fintype.card_congr
              let f : {i // 0 < u' i} → {i : {i // 0 < u i} // 0 < uS i} := fun i => by
                have hpos : 0 < u i.val := by
                  by_contra hn
                  have hz : u' i.val = 0 := by simp [u', hn]
                  have hbad := i.property
                  rw [hz] at hbad
                  norm_num at hbad
                have hposS : 0 < uS ⟨i.val, hpos⟩ := by
                  have ht := i.property
                  dsimp [u'] at ht
                  rw [dite_eq_left hpos] at ht
                  exact ht
                exact ⟨⟨i.val, hpos⟩, hposS⟩
              refine Equiv.ofBijective f ?_
              constructor
              · intro a b h
                apply Subtype.ext
                have h₁ := congrArg (fun x : {i : {i // 0 < u i} // 0 < uS i} => x.val) h
                exact congrArg (fun x : {i // 0 < u i} => x.val) h₁
              · intro b
                refine ⟨⟨b.val.val, ?_⟩, ?_⟩
                · simpa [u', b.val.property] using b.property
                · apply Subtype.ext
                  apply Subtype.ext
                  rfl
            _ ≤ Module.finrank ℝ E := hbound
  exact hP (Fintype.card ι) ι v F w hw hw1 L hL rfl

/-- A standard cloud can be compressed to the symmetric moment dimension
without reducing any prescribed test expectation. -/
theorem reduce_standard_cloud_support
    {d : ℕ} {ι : Type u} [Fintype ι]
    (A : Landau.Velocity.Atom.Cloud ι d) (hA : Standard A.start)
    (F : Space d → ℝ) :
    ∃ (κ : Type u) (_ : Fintype κ) (B : Landau.Velocity.Atom.Cloud κ d),
      Standard B.start ∧
      (∀ i j, rawMoment B.start i j = rawMoment A.start i j) ∧
      (∫ x, F x ∂B.start) ≥ ∫ x, F x ∂A.start ∧
      Fintype.card κ ≤ d + d * (d + 1) / 2 + 1 := by
  classical
  let E := SymQuadratureIndex d → ℝ
  let v : ι → E := fun i => symMomentFeature (A.z i)
  obtain ⟨p',hp'0,hp'1,hvec,hF,hcard⟩ :=
    reduce_weights_iterated v (fun i => F (A.z i)) A.p A.positive A.total
      momentConstantCoord (fun i => momentConstantCoord_feature (A.z i))
  let κ := {i // 0 < p' i}
  let B : Landau.Velocity.Atom.Cloud κ d := {
    z := fun i => A.z i
    p := fun i => p' i
    distinct := fun i j h => Subtype.ext (A.distinct h)
    positive := fun i => i.property
    total := by
      have hpzero : ∀ i, ¬ 0 < p' i → p' i = 0 := by
        intro i hi
        exact le_antisymm (le_of_not_gt (by simpa [gt_iff_lt] using hi)) (hp'0 i)
      exact (sum_subtype_eq_of_zero_off (fun i => 0 < p' i) p' hpzero).trans hp'1 }
  have hmoment_coord (i : Fin d) :
      (∫ x, x i ∂B.start) = (∫ x, x i ∂A.start) := by
    rw [B.integral_start, A.integral_start]
    have hc := congrArg (LinearMap.proj (.inl (.inl i)) : E →ₗ[ℝ] ℝ) hvec
    have hsmall : (∑ k : κ, p' k * A.z k i) = ∑ k : ι, p' k * A.z k i :=
      sum_subtype_eq_of_zero_off (fun k => 0 < p' k) (fun k => p' k * A.z k i) (by
        intro k hk
        have hz : p' k = 0 := le_antisymm
          (le_of_not_gt (by simpa [gt_iff_lt] using hk)) (hp'0 k)
        simp [hz])
    have hc' : (∑ k : ι, p' k * A.z k i) = ∑ k : ι, A.p k * A.z k i := by
      simpa [map_sum, v, symMomentFeature, Pi.smul_apply, smul_eq_mul] using hc
    exact hsmall.trans hc'
  have hmoment_pair (i j : Fin d) :
      (∫ x, x i * x j ∂B.start) = (∫ x, x i * x j ∂A.start) := by
    rw [B.integral_start, A.integral_start]
    have hc := congrArg (LinearMap.proj (.inl (.inr (Sym2.mk i j))) : E →ₗ[ℝ] ℝ) hvec
    have hsmall : (∑ k : κ, p' k * (A.z k i * A.z k j)) =
        ∑ k : ι, p' k * (A.z k i * A.z k j) :=
      sum_subtype_eq_of_zero_off (fun k => 0 < p' k)
        (fun k => p' k * (A.z k i * A.z k j)) (by
        intro k hk
        have hz : p' k = 0 := le_antisymm
          (le_of_not_gt (by simpa [gt_iff_lt] using hk)) (hp'0 k)
        simp [hz])
    have hc' : (∑ k : ι, p' k * (A.z k i * A.z k j)) =
        ∑ k : ι, A.p k * (A.z k i * A.z k j) := by
      simpa [map_sum, v, symMomentFeature, Pi.smul_apply, smul_eq_mul] using hc
    exact hsmall.trans hc'
  have hstd : Standard B.start := by
    refine ⟨B.start_second, B.start_prob, ?_, ?_, ?_⟩
    · intro i
      change (∫ x, x i ∂B.start) = 0
      rw [hmoment_coord]
      exact hA.centered i
    · intro i j hij
      change (∫ x, x i * x j ∂B.start) = 0
      rw [hmoment_pair]
      exact hA.diagonalized i j hij
    · calc
        (∑ i, diagonal B.start i) = ∑ i, diagonal A.start i := by
          change (∑ i, rawMoment B.start i i) = ∑ i, rawMoment A.start i i
          apply Finset.sum_congr rfl
          intro i hi
          exact hmoment_pair i i
        _ = d := hA.trace
  refine ⟨κ, inferInstance, B, hstd, ?_, ?_, ?_⟩
  · intro i j
    change (∫ x, x i * x j ∂B.start) = ∫ x, x i * x j ∂A.start
    exact hmoment_pair i j
  · rw [B.integral_start, A.integral_start]
    have hsmall : (∑ k : κ, p' k * F (A.z k)) = ∑ k : ι, p' k * F (A.z k) := by
      apply sum_subtype_eq_of_zero_off (fun k => 0 < p' k)
        (fun k => p' k * F (A.z k))
      intro k hk
      have hz : p' k = 0 := le_antisymm
        (le_of_not_gt (by simpa [gt_iff_lt] using hk)) (hp'0 k)
      simp [hz]
    exact hsmall.trans_ge hF
  · have hdim : Module.finrank ℝ E = Fintype.card (SymQuadratureIndex d) := by simp [E]
    have hdim' : Module.finrank ℝ E = d + d * (d + 1) / 2 + 1 := by
      rw [hdim, symQuadratureIndex_card_formula]
    simpa [κ, hdim'] using hcard
/-- Symmetric quadrature preserving the diagonal covariance and not lowering
one chosen continuous test expectation. -/
theorem exact_quadrature_symmetric {d : ℕ} {μ : Measure (Space d)}
    (hs : Standard μ) (hb : BoundedStart μ) {f : Space d → ℝ} (hf : Continuous f) :
    ∃ (m : ℕ) (B : Landau.Velocity.Atom.Cloud (Fin m) d),
      Standard B.start ∧
      (∀ i, diagonal B.start i = diagonal μ i) ∧
      (∫ x, f x ∂μ) ≤ ∫ x, f x ∂B.start ∧
      m ≤ d + d * (d + 1) / 2 + 1 := by
  obtain ⟨ρ,hρ,⟨S,hS,hρS⟩,hdiag,hfρ⟩ := exact_quadrature hs hb hf
  have hFew : FewAtoms ρ := ⟨S, by omega, hρS⟩
  obtain ⟨s,_,C,hC⟩ := hFew.cloud hρ.prob
  have hCstd : Standard C.start := hC.symm ▸ hρ
  obtain ⟨κ,hκ,B,hB,hraw,hF,hcard⟩ := reduce_standard_cloud_support C hCstd f
  let m := Fintype.card κ
  let e : Fin m ≃ κ := (Fintype.equivFin κ).symm
  let B' : Landau.Velocity.Atom.Cloud (Fin m) d := {
    z := fun i => B.z (e i)
    p := fun i => B.p (e i)
    distinct := B.distinct.comp e.injective
    positive := fun i => B.positive (e i)
    total := (e.sum_comp B.p).trans B.total }
  have hstart : B'.start = B.start := by
    unfold B' Landau.Velocity.Atom.Cloud.start Landau.Velocity.Atom.Cloud.combine
    exact e.sum_comp (fun k => ENNReal.ofReal (B.p k) • Measure.dirac (B.z k))
  refine ⟨m,B',?_,?_,?_,?_⟩
  · rw [hstart]
    exact hB
  · intro i
    calc
      diagonal B'.start i = diagonal B.start i := by rw [hstart]
      _ = diagonal C.start i := by
        change rawMoment B.start i i = rawMoment C.start i i
        exact hraw i i
      _ = diagonal ρ i := by rw [hC]
      _ = diagonal μ i := hdiag i
  · have hF' : (∫ x, f x ∂B'.start) ≥ ∫ x, f x ∂ρ := by
      have htemp := hF
      rw [hC] at htemp
      rw [hstart]
      exact htemp
    exact hfρ.symm.le.trans hF'
  · dsimp [m]
    exact hcard
/-- Strict positive-time violations have a smaller symmetric
support bound, with the actual diagonal temperature preserved. -/
theorem atomic_violation_symmetric {d : ℕ} [NeZero d] (hd : 2 ≤ d) (E : Experiment d)
    {ν : Curve d} (hv : MomentFlow ν) {t C : ℝ}
    (ht : 0 < t) (hC : 0 ≤ C) (h : C < ScaledD ν t) :
    ∃ (m : ℕ) (B : Landau.Velocity.Atom.Cloud (Fin m) d),
      m ≤ d + d * (d + 1) / 2 + 1 ∧ Standard B.start ∧
      (∀ i, diagonal B.start i = diagonal (ν 0) i) ∧
      C < ScaledD (E.pathLaw B.start) t := by
  obtain ⟨σ,hσ,hb,hm,hv'⟩ := bounded_violation hd E hv ht hC h
  obtain ⟨f,hf,htransfer⟩ := violation_transfer E hd hσ ht hv'
  obtain ⟨m,B,hB,hdiag,hfB,hcardSmall⟩ := exact_quadrature_symmetric hσ hb hf
  have hdiag0 : ∀ i, diagonal B.start i = diagonal (ν 0) i := by
    intro i
    exact (hdiag i).trans (by
      have he := congrFun hm i
      rw [diffusivity,diffusivity] at he
      have hq := (div_left_inj₀ (order_pos hd).ne').mp he
      linarith only [hq])
  refine ⟨m,B,hcardSmall,hB,hdiag0,?_⟩
  exact htransfer B.start hB hdiag (hfB)
/-- Finite support with the symmetric moment bound used by the reduced
quadrature. -/
def FewAtomsSym {d : ℕ} (μ : Measure (Space d)) : Prop :=
  ∃ S : Finset (Space d), S.card ≤ d + d * (d + 1) / 2 + 1 ∧ ∀ᵐ x ∂μ, x ∈ S

theorem FewAtomsSym.cloud {d : ℕ} {μ : Measure (Space d)}
    (h : FewAtomsSym μ) (hp : IsProbabilityMeasure μ) :
    ∃ s : Finset (Space d), s.card ≤ d + d * (d + 1) / 2 + 1 ∧
      ∃ A : Landau.Velocity.Atom.Cloud (↥s) d, A.start = μ := by
  classical
  obtain ⟨S,hS,hs⟩ := h
  let s := S.filter fun x => μ {x} ≠ 0
  have he := Measure.ae_mem_finset_iff.mp hs
  have hs' : μ = ∑ x ∈ s, μ {x} • Measure.dirac x := by
    refine he.trans (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
    intro x hx hy
    have h0 : μ {x} = 0 := by
      by_contra hne
      exact hy (Finset.mem_filter.mpr ⟨hx,hne⟩)
    rw [h0,zero_smul]
  have ht : μ = ∑ x : ↥s, μ {x.val} • Measure.dirac x.val := by
    refine hs'.trans ?_
    exact Finset.sum_subtype s (p := fun x => x ∈ s) (fun _ => Iff.rfl)
      (fun x => μ {x} • Measure.dirac x)
  have hm : (∑ x : ↥s, μ {x.val}) = 1 := by
    have hu := congrArg (fun ρ : Measure (Space d) => ρ Set.univ) ht
    rw [measure_univ,← Measure.sum_fintype,Measure.sum_apply _ MeasurableSet.univ,
      tsum_fintype] at hu
    simpa only [smul_apply,measure_univ,smul_eq_mul,mul_one] using hu.symm
  let A : Landau.Velocity.Atom.Cloud (↥s) d := {
    z := fun x => x.val
    p := fun x => (μ {x.val}).toReal
    distinct := Subtype.val_injective
    positive := fun x => ENNReal.toReal_pos (Finset.mem_filter.mp x.property).2
      (measure_ne_top _ _)
    total := by
      rw [← ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _),hm,ENNReal.toReal_one] }
  refine ⟨s,(Finset.card_filter_le _ _).trans hS,A,?_⟩
  refine Eq.trans ?_ ht.symm
  unfold A Landau.Velocity.Atom.Cloud.start Landau.Velocity.Atom.Cloud.combine
  simp only [ENNReal.ofReal_toReal (measure_ne_top _ _)]
/-- A cloud whose label count satisfies the reduced bound has support
satisfying `FewAtomsSym`. -/
theorem few_sym_of_card {d : ℕ} {ι : Type} [Fintype ι] (B : Landau.Velocity.Atom.Cloud ι d)
    (hB : Fintype.card ι ≤ d + d * (d + 1) / 2 + 1) : FewAtomsSym B.start := by
  classical
  let S := Finset.univ.image B.z
  have hS : S.card ≤ d + d * (d + 1) / 2 + 1 :=
    Finset.card_image_le.trans ((Finset.card_univ (α := ι)).trans_le hB)
  refine ⟨S,hS,?_⟩
  rw [ae_iff]
  change B.start (↑S : Set (Space d))ᶜ = 0
  rw [Landau.Velocity.Atom.Cloud.start,B.apply_combination _ S.measurableSet.compl]
  apply Finset.sum_eq_zero
  intro i hi
  have hmem : B.z i ∈ S := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  simp [Measure.dirac_apply',S.measurableSet.compl,hmem]

theorem with_labels_symmetric {d : ℕ} {μ : Measure (Space d)}
    (hs : Standard μ) (hf : FewAtomsSym μ) :
    ∃ m : Fin (d + d * (d + 1) / 2 + 1 + 1),
      ∃ A : Landau.Velocity.Atom.Cloud (Fin m.val) d, A.start = μ := by
  obtain ⟨s,hc,C,hC⟩ := hf.cloud hs.prob
  let e : Fin s.card ≃ ↥s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  exact ⟨⟨s.card,Nat.lt_succ_of_le hc⟩,
    Peak.relabel C e,(Peak.relabel_start C e).trans hC⟩
namespace Peak

open Landau.Velocity.Atom Landau.Dynamics Landau.Paper.TwoBeamAudit

variable {d : ℕ} [NeZero d] {t : ℝ}

/-- Reduced support bound followed by fixed-label compactness. -/
theorem compact_labels_symmetric {d : ℕ} [NeZero d] {ρ : ℕ → Measure (Space d)}
    (hs : ∀ n, Standard (ρ n)) (hf : ∀ n, FewAtomsSym (ρ n)) :
    ∃ m : ℕ, m ≤ d + d * (d + 1) / 2 + 1 ∧ ∃ x : Point m d, Approachable x ∧
      ∃ (φ : ℕ → ℕ) (B : ℕ → Cloud (Fin m) d), Tendsto φ atTop atTop ∧
        (∀ n, (B n).start = ρ (φ n)) ∧ Tendsto (fun n => code (B n)) atTop (𝓝 x) := by
  have h : ∃ m : Fin (d + d * (d + 1) / 2 + 1 + 1),
      ∃ᶠ n in atTop, ∃ A : Cloud (Fin m.val) d, A.start = ρ n := by
    by_contra hn
    have hu : ∀ᶠ n in atTop, ∀ m : Fin (d + d * (d + 1) / 2 + 1 + 1),
        ¬ ∃ A : Cloud (Fin m.val) d, A.start = ρ n := by
      rw [eventually_all]
      exact fun k => not_frequently.mp (fun h' => hn ⟨k,h'⟩)
    obtain ⟨n,h₀⟩ := hu.exists
    obtain ⟨k,hk⟩ := with_labels_symmetric (hs n) (hf n)
    exact h₀ k hk
  obtain ⟨k,hk⟩ := h
  obtain ⟨ψ,hψ,hc⟩ := exists_seq_forall_of_frequently hk
  choose B hB using hc
  have hb (n : ℕ) : Standard (B n).start := (hB n).symm ▸ hs _
  obtain ⟨x,_,φ,hφ,hx⟩ := valid_subsequence (u := fun n => code (B n))
    (fun n => code_valid (hb n))
  exact ⟨k.val,Nat.le_of_lt_succ k.isLt,x,⟨B ∘ φ,fun n => hb _,hx⟩,ψ ∘ φ,B ∘ φ,
    hψ.comp hφ.tendsto_atTop,fun n => hB (φ n),hx⟩


/-- Every strict excess over the true supremum has a standard cloud witness
with the symmetric support bound. -/
theorem below_sup_cloud_symmetric (hd : 2 ≤ d) (E : Experiment d)
    (ht : 0 < t) {C : ℝ} (h : C < scaledSupremum d t) :
    ∃ (m : ℕ) (A : Cloud (Fin m) d), m ≤ d + d * (d + 1) / 2 + 1 ∧
      Standard A.start ∧ C < ScaledD (E.pathLaw A.start) t := by
  by_cases hC : 0 ≤ C
  · have hn : ¬ ∀ ξ : Curve d, MomentFlow ξ → ScaledD ξ t ≤ C := by
      intro hbound
      exact h.not_ge (Small.fixed_moment_bound hd ht hbound)
    push Not at hn
    obtain ⟨ξ,hξ,hscore⟩ := hn
    obtain ⟨m,A,hcard,hA,_,hbad⟩ := atomic_violation_symmetric hd E hξ ht hC hscore
    exact ⟨m,A,hcard,hA,hbad⟩
  · let A0 := Beams.pair (0 : Fin d)
    let e : Fin 2 ≃ Bool := (Fintype.equivFin Bool).symm
    let A : Cloud (Fin 2) d := {
      z := fun k => A0.z (e k)
      p := fun k => A0.p (e k)
      distinct := A0.distinct.comp e.injective
      positive := fun k => A0.positive (e k)
      total := (e.sum_comp A0.p).trans A0.total }
    refine ⟨2,A,?_,?_,?_⟩
    · have hd' : 2 ≤ d := hd
      omega
    · have hstd : Standard A0.start := Beams.standard (0 : Fin d)
      have hstart : A.start = A0.start := by
        dsimp [A,A0]
        exact e.sum_comp (fun k => ENNReal.ofReal (A0.p k) • Measure.dirac (A0.z k))
      rw [hstart]
      exact hstd
    · have hneg : C < 0 := lt_of_not_ge hC
      have hscore : 0 ≤ ScaledD (E.pathLaw A.start) t :=
        mul_nonneg (exp_pos ht).le ENNReal.toReal_nonneg
      exact lt_of_lt_of_le hneg hscore

/-- A reduced finite support sequence has a fixed-label compact subsequence. -/
theorem section_subsequence_symmetric (hd : 2 ≤ d) (ht : 0 < t)
    {τ : ℕ → ℝ} (hτ : Tendsto τ atTop (𝓝 t)) (hp : ∀ n, 0 < τ n) :
    ∃ m : ℕ, m ≤ d + d * (d + 1) / 2 + 1 ∧ ∃ x : Point m d, Approachable x ∧
      ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧
        Tendsto (fun n => scaledSupremum d (τ (φ n))) atTop (𝓝 (value x t)) := by
  obtain ⟨E,_,_,_⟩ := universal_realization hd
  choose m A hcard hs hscore using fun n => below_sup_cloud_symmetric hd E (hp n)
    (sub_lt_self (scaledSupremum d (τ n))
      (show 0 < 1 / ((n:ℝ)+1) by positivity))
  have hf : ∀ n, FewAtomsSym (A n).start := by
    intro n
    apply few_sym_of_card
    simpa using hcard n
  have hu : Tendsto (fun n => scaledSupremum d (τ n) - ScaledD (E.pathLaw (A n).start) (τ n))
      atTop (𝓝 0) := by
    apply squeeze_zero (fun n => sub_nonneg.mpr
      (Small.atomic_upper E hd (hp n) (hs n))) _ tendsto_one_div_add_atTop_nhds_zero_nat
    intro n
    exact (sub_lt_comm.mp (hscore n)).le
  obtain ⟨m,hm,x,hx,φ,B,hφ,hB,hcode⟩ := compact_labels_symmetric hs hf
  have hb (n : ℕ) : Standard (B n).start := (hB n).symm ▸ hs (φ n)
  have hv := Peak.convergence hd E hb hcode ht (hτ.comp hφ)
  refine ⟨m,hm,x,hx,φ,hφ,?_⟩
  have hh := (hu.comp hφ).add hv
  rw [zero_add] at hh
  apply hh.congr'
  filter_upwards with n
  simp only [Function.comp_apply,hB,sub_add_cancel]

theorem section_max_symmetric (hd : 2 ≤ d) (ht : 0 < t) :
    ∃ m : ℕ, m ≤ d + d * (d + 1) / 2 + 1 ∧ ∃ x : Point m d, Approachable x ∧
      value x t = scaledSupremum d t := by
  obtain ⟨m,hm,x,hx,φ,_,h⟩ := section_subsequence_symmetric hd ht
    (τ := fun _ => t) tendsto_const_nhds (fun _ => ht)
  exact ⟨m,hm,x,hx,tendsto_nhds_unique h tendsto_const_nhds⟩
/-- The actual objective attains its supremum with the reduced support
bound. -/
theorem maximum_symmetric (hd : 2 ≤ d) (ht : 0 < t) :
    IsGreatest (Peak.scores d t (d + d * (d + 1) / 2 + 1)) (scaledSupremum d t) := by
  constructor
  · obtain ⟨m,hm,x,hx,h⟩ := section_max_symmetric hd ht
    obtain ⟨u,hu,_⟩ := slice_exists hd hx.valid ht
    exact ⟨m,hm,x,u,hx.valid,hu,(value_eq hd hx.valid ht hu).symm.trans h⟩
  · rintro v ⟨m,_,x,u,hx,hu,rfl⟩
    exact objective_upper hd hx ht hu

/-- The sharp conjecture only needs to be checked on the reduced support
family; compactness and exact quadrature recover the full supremum. -/
theorem peak_iff_symmetric (hd : 2 ≤ d) :
    Twin.bestConstant d = (d:ℝ)+1 ↔
      ∀ (m : ℕ), m ≤ d + d * (d + 1) / 2 + 1 → ∀ (x : Point m d),
        Approachable x → ∀ t : ℝ, 0 < t → scale t ≤ 13/16 →
          value x t ≤ (d:ℝ)+1 := by
  constructor
  · intro h m hm x hx t ht hb
    exact (value_le hd hx ht).trans_eq h
  · intro h
    have hl := (Twin.proposition_eight hd).1
    apply le_antisymm
    · by_contra hn
      have hgt : (d:ℝ)+1 < Twin.bestConstant d := lt_of_not_ge hn
      obtain ⟨m₀,_,x₀,τ,hx₀,hτ,hscale,hbest⟩ := Peak.attain hd hgt
      obtain ⟨m,hm,x,hx,hmax⟩ := section_max_symmetric hd hτ
      have hsmall := h m hm x hx τ hτ hscale
      have hcompare : value x₀ τ ≤ value x τ :=
        (section_upper hd hx₀ hτ).trans_eq hmax.symm
      exact (not_le_of_gt hgt) (hbest ▸ hcompare.trans hsmall)
    · exact hl
/-- Fisher-space formulation of the conjecture with the improved support
bound. -/
theorem valid_fisher_iff_symmetric (hd : 2 ≤ d) :
    Twin.bestConstant d = (d:ℝ)+1 ↔
      ∀ (m : ℕ), m ≤ d + d * (d + 1) / 2 + 1 → ∀ (x : Point m d), Valid x →
        ∀ t : ℝ, 0 < t → scale t ≤ 13/16 →
          ∀ u, Slice x t u → objective x t u ≤ (d:ℝ)+1 := by
  rw [peak_iff_symmetric hd]
  constructor
  · intro h m hm x hx t ht hb u hu
    exact (value_eq hd hx ht hu).symm.trans_le (h m hm x (approachable_of_valid hx) t ht hb)
  · intro h m hm x hx t ht hb
    obtain ⟨u,hu,_⟩ := slice_exists hd hx.valid ht
    exact (value_eq hd hx.valid ht hu).trans_le (h m hm x hx.valid t ht hb u hu)

/-- The extended-real physical criterion is equivalent to testing the
reduced finite-cloud family. -/
theorem physical_iff_symmetric (hd : 2 ≤ d) :
    letI : NeZero d := ⟨by omega⟩
    (∀ (f : ℝ → Paper.V d → ℝ), testData f → ∀ t : ℝ, 0 < t →
      ENNReal.ofReal (Real.exp (2*t)-1) * Paper.production (f t) ≤ (d:ℝ≥0∞)+1) ↔
      ∀ (m : ℕ), m ≤ d + d * (d + 1) / 2 + 1 → ∀ (x : Point m d), Valid x →
        ∀ t : ℝ, 0 < t → scale t ≤ 13/16 →
          ∀ u, Slice x t u → objective x t u ≤ (d:ℝ)+1 := by
  let _ : NeZero d := ⟨by omega⟩
  exact (Peak.physical_iff hd).trans
    ((Peak.valid_fisher_iff hd).symm.trans (valid_fisher_iff_symmetric hd))
/-- Extended-real maximum on the reduced support family, in the original
fixed-time formulation. -/
theorem physical_maximum_symmetric (hd : 2 ≤ d) (ht : 0 < t) :
    letI : NeZero d := ⟨by omega⟩
    IsGreatest (ENNReal.ofReal '' Peak.scores d t (d + d * (d + 1) / 2 + 1))
      (ENNReal.ofReal (Real.exp (2*t)-1) *
        (⨆ (f : ℝ → Paper.V d → ℝ) (_ : testData f), Paper.production (f t))) := by
  let _ : NeZero d := ⟨by omega⟩
  rw [Peak.physical_time hd ht]
  have h := maximum_symmetric hd ht
  refine ⟨⟨_,h.1,rfl⟩,?_⟩
  rintro _ ⟨v,hv,rfl⟩
  exact ENNReal.ofReal_le_ofReal (h.2 hv)
end Peak
end
end Landau.Sharp
