module

public import Landau.StrongDerivative

@[expose] public section

/-! On a zero level set of a nonnegative Sobolev function, its weak gradient
vanishes almost everywhere. -/

namespace Landau.Velocity
open MeasureTheory Set Filter Topology Dynamics
open scoped RealInnerProductSpace
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000

variable {d : ℕ} {u : Space d → ℝ} {G : VectorField d}

private theorem WeakGradient.zero_level_pairing (h : WeakGradient u G)
    (hu : MemLp u 2 volume) (hg : ∀ i, MemLp (fun x => G x i) 2 volume)
    (hu₀ : ∀ x, 0 ≤ u x) (i : Fin d) {ψ : Space d → ℝ}
    (hψ : MemLp ψ 2 volume) (hψ₀ : ∀ x, 0 ≤ ψ x)
    (hψ_support : ∀ x, ψ x ≠ 0 → u x = 0) :
    (∫ x, ψ x * G x i) = 0 := by
  let g : VelocityL2 d := hu.toLp u
  let v : VelocityL2 d := (hg i).toLp (fun x => G x i)
  let ψ₂ : VelocityL2 d := hψ.toLp ψ
  have hg' : g =ᵐ[volume] u := hu.coeFn_toLp
  have hv' : v =ᵐ[volume] fun x => G x i := (hg i).coeFn_toLp
  have hderiv := h.strong_derivative i hg' hv'
  have hinnerCont : Continuous (fun z : VelocityL2 d => ⟪ψ₂,z⟫) :=
    continuous_const.inner continuous_id
  have hpairlim : Tendsto (fun t => ⟪ψ₂, slope (translateL2 i g) 0 t⟫)
      (𝓝[≠] (0:ℝ)) (𝓝 ⟪ψ₂,v⟫) :=
    by
      convert (hinnerCont.tendsto v).comp hderiv.tendsto_slope_zero using 1
      ext t
      simp only [Function.comp_apply, slope_def_module, zero_add,
        translateL2_zero, sub_zero]
  have hqrep (t : ℝ) (ht : t ≠ 0) :
      slope (translateL2 i g) 0 t =ᵐ[volume]
        (fun x => (u (x+t • e i)-u x)/t) := by
    have hslope : slope (translateL2 i g) 0 t =
        t⁻¹ • (translateL2 i g t - g) := by
      rw [slope_def_module, translateL2_zero, sub_zero]
    rw [hslope]
    filter_upwards [Lp.coeFn_smul t⁻¹ (translateL2 i g t - g),
      Lp.coeFn_sub (translateL2 i g t) g, translateL2_ae i hg' t, hg'] with
      x hsm hsub htx hx
    simp only [Pi.smul_apply, smul_eq_mul] at hsm
    simp only [Pi.sub_apply] at hsub
    rw [hsm, hsub, htx, hx]
    field_simp [ht]
  have hpair (t : ℝ) (ht : t ≠ 0) :
      ⟪ψ₂, slope (translateL2 i g) 0 t⟫ =
        ∫ x, ψ x * ((u (x+t • e i)-u x)/t) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hψ.coeFn_toLp,hqrep t ht] with x hψx hqx
    rw [Real.inner_apply, hψx, hqx, mul_comm]
  have hpos : 0 ≤ ⟪ψ₂,v⟫ := by
    apply ge_of_tendsto (hpairlim.mono_left (nhdsGT_le_nhdsNE 0))
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [hpair t (ne_of_gt ht)]
    apply integral_nonneg
    intro x
    by_cases hz : u x = 0
    · have hn : 0 ≤ u (x+t • e i)-u x := by
        rw [hz]
        simpa using hu₀ (x+t • e i)
      exact mul_nonneg (hψ₀ x) (div_nonneg hn ht.le)
    · have hψx : ψ x = 0 := by
        by_contra hne
        exact hz (hψ_support x hne)
      simp [hψx]
  have hneg : ⟪ψ₂,v⟫ ≤ 0 := by
    apply le_of_tendsto (hpairlim.mono_left (nhdsLT_le_nhdsNE 0))
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [hpair t (ne_of_lt ht)]
    apply integral_nonpos
    intro x
    by_cases hz : u x = 0
    · have hn : 0 ≤ u (x+t • e i)-u x := by
        rw [hz]
        simpa using hu₀ (x+t • e i)
      exact mul_nonpos_of_nonneg_of_nonpos (hψ₀ x) (div_nonpos_of_nonneg_of_nonpos hn ht.le)
    · have hψx : ψ x = 0 := by
        by_contra hne
        exact hz (hψ_support x hne)
      simp [hψx]
  have hinner : ⟪ψ₂,v⟫ = 0 := le_antisymm hneg hpos
  have hresult : (∫ x, ψ x * G x i) = ⟪ψ₂,v⟫ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hψ.coeFn_toLp,hv'] with x hψx hvx
    rw [Real.inner_apply, hψx, hvx, mul_comm]
  exact hresult.trans hinner

theorem WeakGradient.zero_level (h : WeakGradient u G) (hu : MemLp u 2 volume)
    (hg : ∀ i, MemLp (fun x => G x i) 2 volume) (hu₀ : ∀ x, 0 ≤ u x) :
    ∀ᵐ x ∂volume, u x = 0 → G x = 0 := by
  classical
  let Z : Set (Space d) := {x | u x = 0}
  have hZ : NullMeasurableSet Z volume :=
    hu.aestronglyMeasurable.aemeasurable.nullMeasurableSet_preimage
      (show MeasurableSet ({(0:ℝ)} : Set ℝ) from measurableSet_singleton 0)
  have hcoord (i : Fin d) : ∀ᵐ x ∂volume, u x = 0 → G x i = 0 := by
    let pos : Space d → ℝ := fun x => max (G x i) 0
    let neg : Space d → ℝ := fun x => max (-(G x i)) 0
    let ψp : Space d → ℝ := Z.indicator pos
    let ψn : Space d → ℝ := Z.indicator neg
    have hp : MemLp pos 2 volume := (hg i).pos_part
    have hn : MemLp neg 2 volume := (hg i).neg_part
    have hψp : MemLp ψp 2 volume := hp.indicator hZ
    have hψn : MemLp ψn 2 volume := hn.indicator hZ
    have hp₀ : ∀ x, 0 ≤ ψp x := by
      intro x
      by_cases hx : x ∈ Z
      · simp only [ψp, Set.indicator_of_mem hx, pos]
        exact le_max_right _ _
      · simp [ψp, hx]
    have hn₀ : ∀ x, 0 ≤ ψn x := by
      intro x
      by_cases hx : x ∈ Z
      · simp only [ψn, Set.indicator_of_mem hx, neg]
        exact le_max_right _ _
      · simp [ψn, hx]
    have hpsupp : ∀ x, ψp x ≠ 0 → u x = 0 := by
      intro x hx
      by_contra hux
      have hz : x ∉ Z := by simpa [Z] using hux
      simp [ψp, hz] at hx
    have hnsupp : ∀ x, ψn x ≠ 0 → u x = 0 := by
      intro x hx
      by_contra hux
      have hz : x ∉ Z := by simpa [Z] using hux
      simp [ψn, hz] at hx
    have hpairp := h.zero_level_pairing hu hg hu₀ i hψp hp₀ hpsupp
    have hpairn := h.zero_level_pairing hu hg hu₀ i hψn hn₀ hnsupp
    have hpSq : Integrable (Z.indicator (fun x => pos x ^ 2)) volume :=
      hp.integrable_sq.indicator₀ hZ
    have hnSq : Integrable (Z.indicator (fun x => neg x ^ 2)) volume :=
      hn.integrable_sq.indicator₀ hZ
    have hpInt : (∫ x, Z.indicator (fun x => pos x ^ 2) x) = 0 := by
      have heq : (fun x : Space d => ψp x * G x i) =
          Z.indicator (fun x => pos x ^ 2) := by
        funext x
        by_cases hx : x ∈ Z
        · by_cases hgi : 0 ≤ G x i
          · simp only [ψp, Set.indicator_of_mem hx, pos, max_eq_left hgi]
            ring
          · have hgi' : G x i < 0 := lt_of_not_ge hgi
            simp [ψp, Set.indicator_of_mem hx, pos, max_eq_right hgi'.le]
        · simp [ψp, Set.indicator_of_notMem hx]
      calc
        (∫ x, Z.indicator (fun x => pos x ^ 2) x) = ∫ x, ψp x * G x i := by
          apply integral_congr_ae
          exact (ae_of_all _ fun x => (congrFun heq x).symm)
        _ = 0 := hpairp
    have hnInt : (∫ x, Z.indicator (fun x => neg x ^ 2) x) = 0 := by
      have heq : (fun x : Space d => ψn x * G x i) =
          (fun x => -(Z.indicator (fun y => neg y ^ 2) x)) := by
        funext x
        by_cases hx : x ∈ Z
        · by_cases hgi : 0 ≤ G x i
          · simp [ψn, Set.indicator_of_mem hx, neg,
              max_eq_right (neg_nonpos.mpr hgi)]
          · have hgi' : G x i < 0 := lt_of_not_ge hgi
            have hnpos : 0 < -G x i := neg_pos.mpr hgi'
            simp only [ψn, Set.indicator_of_mem hx, neg, max_eq_left hnpos.le]
            ring
        · simp [ψn, Set.indicator_of_notMem hx]
      calc
        (∫ x, Z.indicator (fun x => neg x ^ 2) x) = -∫ x, ψn x * G x i := by
          have heq' : (fun x : Space d => Z.indicator (fun y => neg y ^ 2) x) =
              (fun x => -(ψn x * G x i)) := by
            funext x
            have he := congrFun heq x
            linarith
          rw [← integral_neg]
          apply integral_congr_ae
          exact ae_of_all _ fun x => congrFun heq' x
        _ = 0 := by rw [hpairn, neg_zero]
    have hpZero : ∀ᵐ x ∂volume, Z.indicator (fun x => pos x ^ 2) x = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae
        (ae_of_all _ fun x => by
          by_cases hx : x ∈ Z
          · simp [Set.indicator_of_mem hx, sq_nonneg]
          · simp [Set.indicator_of_notMem hx])
        hpSq).mp hpInt
    have hnZero : ∀ᵐ x ∂volume, Z.indicator (fun x => neg x ^ 2) x = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae
        (ae_of_all _ fun x => by
          by_cases hx : x ∈ Z
          · simp [Set.indicator_of_mem hx, sq_nonneg]
          · simp [Set.indicator_of_notMem hx])
        hnSq).mp hnInt
    filter_upwards [hpZero,hnZero] with x hpx hnx
    intro hux
    have hpx' : pos x ^ 2 = 0 := by simpa [pos, Z, hux] using hpx
    have hnx' : neg x ^ 2 = 0 := by simpa [neg, Z, hux] using hnx
    have hle : G x i ≤ 0 := by
      by_contra hnot
      have hpos : 0 < G x i := lt_of_not_ge hnot
      simp [pos, max_eq_left hpos.le] at hpx'
      exact (ne_of_gt hpos) hpx'
    have hge : 0 ≤ G x i := by
      by_contra hnot
      have hneg : G x i < 0 := lt_of_not_ge hnot
      have hpos : 0 < -G x i := neg_pos.mpr hneg
      simp [neg, max_eq_left hpos.le] at hnx'
      exact (ne_of_gt hpos) (by simpa using hnx')
    exact le_antisymm hle hge
  filter_upwards [ae_all_iff.mpr hcoord] with x hx
  intro hux
  ext i
  exact hx i hux

end
end Landau.Velocity
