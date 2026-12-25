module
public import Sharp.Fisher

@[expose] public section
namespace Landau.Sharp
open MeasureTheory Set Filter Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option linter.style.haveILetI false

private theorem ac_max {a b : ℝ} {f g : ℝ → ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b)
    (hg : AbsolutelyContinuousOnInterval g a b) :
    AbsolutelyContinuousOnInterval (fun x => max (f x) (g x)) a b := by
  have hLip : LipschitzWith 1 (fun x : ℝ => |x|) := by
    apply LipschitzWith.mk_one
    intro x y
    rw [Real.dist_eq]
    exact abs_abs_sub_abs_le x y
  have habs : AbsolutelyContinuousOnInterval (fun x => |f x-g x|) a b :=
    hLip.comp_absolutelyContinuousOnInterval (hf.sub hg)
  have hsum : AbsolutelyContinuousOnInterval
      (fun x => f x + g x + |f x-g x|) a b := (hf.add hg).add habs
  have hhalf := hsum.const_mul (1/2)
  apply hhalf.congr
  intro x hx
  change (1/2) * (f x + g x + |f x-g x|) = max (f x) (g x)
  rcases le_total (f x) (g x) with h | h
  · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
    ring

/-- A finite coordinate maximum preserves absolute continuity. -/
theorem finite_max_ac {α : Type*} [Fintype α] [Nonempty α]
    {a b : ℝ} (f : α → ℝ → ℝ)
    (hf : ∀ i, AbsolutelyContinuousOnInterval (f i) a b) :
    AbsolutelyContinuousOnInterval
      (fun x => Finset.univ.sup' Finset.univ_nonempty (fun i => f i x)) a b := by
  let F : α → ℝ → ℝ := f
  let P : (ℝ → ℝ) → Prop := fun g => AbsolutelyContinuousOnInterval g a b
  have hmax : ∀ g₁ : ℝ → ℝ, P g₁ → ∀ g₂ : ℝ → ℝ, P g₂ → P (g₁ ⊔ g₂) := by
    intro g₁ h₁ g₂ h₂
    change AbsolutelyContinuousOnInterval (fun x => max (g₁ x) (g₂ x)) a b
    exact ac_max h₁ h₂
  have hsup : P (Finset.univ.sup' Finset.univ_nonempty F) := by
    apply Finset.sup'_induction (s := Finset.univ) (H := Finset.univ_nonempty) (f := F)
    · exact hmax
    · intro i hi
      exact hf i
  have heq : (fun x => (Finset.univ.sup' Finset.univ_nonempty F) x) =
      (fun x => Finset.univ.sup' Finset.univ_nonempty (fun i => f i x)) := by
    funext x
    exact Finset.sup'_apply Finset.univ_nonempty F x
  rw [← heq]
  exact hsup

/-- At a point where the finite maximum and every coordinate are differentiable,
the derivative of the maximum agrees with each coordinate that attains it. -/
theorem finite_max_deriv_contact {α : Type*} [Fintype α] [Nonempty α]
    (f : α → ℝ → ℝ) {x v w : ℝ} (i : α)
    (hi : HasDerivAt (f i) v x)
    (hmax : HasDerivAt
      (fun y => Finset.univ.sup' Finset.univ_nonempty (fun j => f j y)) w x)
    (hcontact : f i x = Finset.univ.sup' Finset.univ_nonempty (fun j => f j x)) :
    v = w := by
  let Z : ℝ → ℝ := fun y => Finset.univ.sup' Finset.univ_nonempty (fun j => f j y)
  have hle (y : ℝ) : f i y - Z y ≤ f i x - Z x := by
    have hbound : f i y ≤ Z y := Finset.le_sup' (f := fun j => f j y) (by simp)
    dsimp [Z]
    rw [hcontact]
    linarith
  have hlocal : IsLocalMax (fun y => f i y - Z y) x :=
    Filter.Eventually.of_forall hle
  have heq := hlocal.hasDerivAt_eq_zero (hi.sub (by simpa [Z] using hmax))
  linarith

/-- Almost everywhere, if a finite maximum is above the barrier and every
coordinate attaining it has nonpositive derivative, then the maximum has
nonpositive derivative as well. -/
theorem finite_max_deriv_nonpos_ae {α : Type*} [Fintype α] [Nonempty α]
    {a b : ℝ} (f : α → ℝ → ℝ)
    (hAC : AbsolutelyContinuousOnInterval
      (fun x => Finset.univ.sup' Finset.univ_nonempty (fun i => f i x)) a b)
    (hcoord : ∀ᵐ x, x ∈ uIcc a b → ∀ i, DifferentiableAt ℝ (f i) x)
    (hbound : ∀ᵐ x, x ∈ uIcc a b →
      1 < Finset.univ.sup' Finset.univ_nonempty (fun i => f i x) →
      ∀ i, f i x = Finset.univ.sup' Finset.univ_nonempty (fun j => f j x) →
        deriv (f i) x ≤ 0) :
    ∀ᵐ x, x ∈ uIcc a b →
      1 < Finset.univ.sup' Finset.univ_nonempty (fun i => f i x) →
      deriv (fun y => Finset.univ.sup' Finset.univ_nonempty (fun i => f i y)) x ≤ 0 := by
  filter_upwards [hAC.ae_differentiableAt, hcoord, hbound]
    with x hmaxdiff hfd hb hxI hx
  obtain ⟨i, hi, hcontact⟩ :=
    Finset.exists_mem_eq_sup' (s := Finset.univ) (H := Finset.univ_nonempty)
      (f := fun i => f i x)
  have hderiv : HasDerivAt (fun y => Finset.univ.sup' Finset.univ_nonempty
      (fun j => f j y))
      (deriv (fun y => Finset.univ.sup' Finset.univ_nonempty (fun j => f j y)) x) x :=
    (hmaxdiff hxI).hasDerivAt
  have heq := finite_max_deriv_contact f i (hfd hxI i).hasDerivAt hderiv hcontact.symm
  rw [← heq]
  exact hb hxI hx i hcontact.symm

/-- AC barrier closure: an absolutely continuous maximum cannot cross above
one if its derivative is nonpositive whenever it is above one. The clamp
`max 1 Z` handles the threshold: at `Z=1` it has a local minimum, and below
one it is locally constant. -/
theorem ac_barrier_of_deriv {a b : ℝ} (hab : a ≤ b) (Z : ℝ → ℝ)
    (hZac : AbsolutelyContinuousOnInterval Z a b)
    (hinit : Z a ≤ 1)
    (hderiv : ∀ᵐ x, x ∈ Icc a b → 1 < Z x → deriv Z x ≤ 0) :
    Z b ≤ 1 := by
  let H : ℝ → ℝ := fun x => max 1 (Z x)
  have hconst : AbsolutelyContinuousOnInterval (fun _ : ℝ => (1:ℝ)) a b :=
    (LipschitzWith.const (1:ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval
  have hHac : AbsolutelyContinuousOnInterval H a b := by
    simpa [H] using ac_max hconst hZac
  have hHdiff := hHac.ae_differentiableAt
  have hZdiff := hZac.ae_differentiableAt
  have hHnonpos : ∀ᵐ x ∂volume.restrict (Icc a b), deriv H x ≤ 0 := by
    apply (ae_restrict_iff' measurableSet_Icc).2
    filter_upwards [hHdiff, hZdiff, hderiv, volume.ae_ne a, volume.ae_ne b]
      with x hHd hZd hD hxa hxb hxI
    have hxIoo : x ∈ Ioo a b := ⟨lt_of_le_of_ne hxI.1 (Ne.symm hxa),
      lt_of_le_of_ne hxI.2 hxb⟩
    have hnhds : uIcc a b ∈ 𝓝 x := by
      rw [uIcc_of_le hab]
      exact Icc_mem_nhds hxIoo.1 hxIoo.2
    by_cases hgt : 1 < Z x
    · have hcont := hZac.continuousOn.continuousAt hnhds
      have hnear : ∀ᶠ y in 𝓝 x, 1 < Z y :=
        hcont.eventually (isOpen_Ioi.mem_nhds hgt)
      have heq : (fun y => H y) =ᶠ[𝓝 x] Z := by
        filter_upwards [hnear] with y hy
        simp [H, max_eq_right (le_of_lt hy)]
      have hz' : HasDerivAt Z (deriv Z x) x :=
        hZd (by simpa [uIcc_of_le hab] using hxI) |>.hasDerivAt
      have hH' : HasDerivAt H (deriv Z x) x := hz'.congr_of_eventuallyEq heq
      have heqderiv : deriv H x = deriv Z x := hH'.deriv
      rw [heqderiv]
      exact hD hxI hgt
    · by_cases heq : Z x = 1
      · have hH' : HasDerivAt H (deriv H x) x := (hHd (by simpa [uIcc_of_le hab] using hxI)).hasDerivAt
        have hmin : IsLocalMin H x := Filter.Eventually.of_forall (fun y => by
          change H x ≤ H y
          dsimp [H]
          rw [heq]
          simp [max_self])
        have hz := hmin.hasDerivAt_eq_zero hH'
        rw [hz]
      · have hlt : Z x < 1 := lt_of_le_of_ne (le_of_not_gt hgt) heq
        have hcont := hZac.continuousOn.continuousAt hnhds
        have hnear : ∀ᶠ y in 𝓝 x, Z y < 1 :=
          hcont.eventually (isOpen_Iio.mem_nhds hlt)
        have heqfun : (fun y => H y) =ᶠ[𝓝 x] (fun _ => (1:ℝ)) := by
          filter_upwards [hnear] with y hy
          simp [H, max_eq_left (le_of_lt hy)]
        have hH' : HasDerivAt H 0 x :=
          (hasDerivAt_const x (1:ℝ)).congr_of_eventuallyEq heqfun
        rw [hH'.deriv]
  have hnonneg : 0 ≤ ∫ x in a..b, -deriv H x := by
    apply intervalIntegral.integral_nonneg_of_ae_restrict hab
    filter_upwards [hHnonpos] with x hx
    exact neg_nonneg.mpr hx
  have hsub : H b - H a ≤ 0 := by
    rw [intervalIntegral.integral_neg, hHac.integral_deriv_eq_sub] at hnonneg
    linarith
  have hHa : H a = 1 := max_eq_left hinit
  have hbnd : H b ≤ 1 := by rw [← hHa]; linarith
  exact (le_max_right 1 (Z b)).trans hbnd

/-- At a coordinate that realizes the spatial maximum of `a I`, the coupled
linear term is nonpositive. This is the key scalar maximum principle step. -/
theorem max_contact_source_nonpos {d : ℕ} {q a m z : ℝ}
    (hq : 0 < q) (hm : 0 ≤ m)
    (I : Fin d → ℝ) (i : Fin d)
    (hI : ∀ j, 0 ≤ I j) (hmax : ∀ j, a * I j ≤ z)
    (hcontact : a * I i = z) (hz : 1 ≤ z) :
    m * I i * (1-z) + (∑ j, a * I j - (d:ℝ) * (a * I i)) / q ≤ 0 := by
  have hsum : ∑ j, a * I j ≤ (d:ℝ) * z := by
    calc
      ∑ j, a * I j ≤ ∑ j : Fin d, z := Finset.sum_le_sum fun j hj => hmax j
      _ = (d:ℝ) * z := by simp [Finset.sum_const, Fintype.card_fin, nsmul_eq_mul]
  have hfirst : m * I i * (1-z) ≤ 0 := by
    have hprod : 0 ≤ m * I i := mul_nonneg hm (hI i)
    exact mul_nonpos_of_nonneg_of_nonpos hprod (sub_nonpos.mpr hz)
  have hsecond : ∑ j, a * I j - (d:ℝ) * (a * I i) ≤ 0 := by
    rw [hcontact]
    linarith
  exact add_nonpos hfirst (div_nonpos_of_nonpos_of_nonneg hsecond hq.le)

/-- Product differentiation converts the coordinate Fisher inequality into
the closed maximum contact inequality. No estimate on `m` beyond nonnegativity
is used. -/
theorem max_product_derivative_bound {d : ℕ} {q a m : ℝ}
    (ha : 0 ≤ a) (ha' : ℝ) (I I' : Fin d → ℝ)
    (haderiv : ha' = 2 * (m-a))
    (hIderiv : ∀ i, I' i / 2 ≤ I i + (∑ j, I j - (d:ℝ)*I i)/q - m*(I i)^2)
    (i : Fin d) :
    (ha' * I i + a * I' i)/2 ≤
      m * I i * (1-a*I i) + (∑ j, a*I j - (d:ℝ)*(a*I i))/q := by
  have hsum : (∑ j, a * I j) = a * (∑ j, I j) := by rw [Finset.mul_sum]
  calc
    (ha' * I i + a * I' i)/2 =
        (m-a)*I i + a*(I' i/2) := by
          rw [haderiv]
          ring
    _ ≤ (m-a)*I i + a*(I i + (∑ j, I j-(d:ℝ)*I i)/q-m*(I i)^2) := by
          calc
            _ = a*(I' i/2)+(m-a)*I i := by ring
            _ ≤ a*(I i + (∑ j, I j-(d:ℝ)*I i)/q-m*(I i)^2)+(m-a)*I i := by
              nlinarith [mul_le_mul_of_nonneg_left (hIderiv i) ha]
            _ = _ := by ring
    _ = m*I i*(1-a*I i) + (∑ j, a*I j-(d:ℝ)*(a*I i))/q := by
          rw [hsum]
          ring

/-- AC invariant for the coupled Fisher system. The only trajectory inputs are
absolute continuity, nonnegativity, and the stated a.e. differential
inequalities. The finite-coordinate maximum supplies the missing coupling
sign at each contact point. -/
theorem coordinate_product_cap {d : ℕ} {q t : ℝ}
    (hd : 2 ≤ d) (hq : q = (d:ℝ)-1) (ht : 0 ≤ t)
    (a m : ℝ → ℝ) (I : Fin d → ℝ → ℝ)
    (haAC : AbsolutelyContinuousOnInterval a 0 t)
    (hIAC : ∀ i, AbsolutelyContinuousOnInterval (I i) 0 t)
    (ha0 : a 0 = 0)
    (hstate : ∀ x ∈ Icc 0 t, 0 ≤ a x ∧ ∀ i, 0 ≤ I i x)
    (hm : ∀ᵐ x, x ∈ Icc 0 t → 0 ≤ m x)
    (haODE : ∀ᵐ x, x ∈ Icc 0 t → deriv a x / 2 = m x-a x)
    (hIODE : ∀ᵐ x, x ∈ Icc 0 t → ∀ i,
      deriv (I i) x / 2 ≤ I i x + (∑ j, I j x-(d:ℝ)*I i x)/q-m x*(I i x)^2) :
    ∀ i, a t * I i t ≤ 1 := by
  letI : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have hqpos : 0 < q := by
    rw [hq]
    have hdreal : (1:ℝ) < (d:ℝ) := by exact_mod_cast (show 1 < d by omega)
    linarith
  let f : Fin d → ℝ → ℝ := fun i x => a x * I i x
  let Z : ℝ → ℝ := fun x => Finset.univ.sup' Finset.univ_nonempty (fun i => f i x)
  have hZAC : AbsolutelyContinuousOnInterval Z 0 t := by
    simpa [Z, f] using finite_max_ac (fun i x => a x * I i x)
      (fun i => haAC.mul (hIAC i))
  have hZ0 : Z 0 = 0 := by
    simp [Z, f, ha0, Finset.sup'_const]
  have hcoord : ∀ᵐ x, x ∈ uIcc 0 t → ∀ i, DifferentiableAt ℝ (f i) x := by
    have hIderiv : ∀ᵐ x, ∀ i, x ∈ uIcc 0 t → DifferentiableAt ℝ (I i) x :=
      ae_all_iff.2 fun i => (hIAC i).ae_differentiableAt
    filter_upwards [haAC.ae_differentiableAt, hIderiv] with x hax hix hxU
    intro i
    exact (hax hxU).mul (hix i hxU)
  have hcontactBound : ∀ᵐ x, x ∈ uIcc 0 t → 1 < Z x →
      ∀ i, f i x = Z x → deriv (f i) x ≤ 0 := by
    filter_upwards [hm, haODE, hIODE, haAC.ae_differentiableAt,
      ae_all_iff.2 (fun i => (hIAC i).ae_differentiableAt)]
      with x hmx hax hix haxDiff hixDiff hxU hgt i hcontact
    have hxIcc : x ∈ Icc 0 t := by simpa [uIcc_of_le ht] using hxU
    have hst := hstate x hxIcc
    have haderiv : deriv a x = 2*(m x-a x) := by linarith [hax hxIcc]
    have hproduct := max_product_derivative_bound (hst.1) (deriv a x)
      (fun j => I j x) (fun j => deriv (I j) x) haderiv
      (fun j => hix hxIcc j) i
    have hcontact' : a x * I i x = Z x := by simpa [f] using hcontact
    have hsource := max_contact_source_nonpos (a := a x) (z := Z x) hqpos
      (hmx hxIcc) (fun j => hst.2 j) (I := fun j => I j x) (i := i)
      (hmax := fun j => by
        have hle := Finset.le_sup' (s := Finset.univ) (f := fun k => f k x)
          (by simp : j ∈ Finset.univ)
        change f j x ≤ Z x
        exact hle)
      hcontact' (by linarith)
    have hp := (haxDiff hxU).hasDerivAt.mul ((hixDiff i hxU).hasDerivAt)
    have hformula : deriv (f i) x = deriv a x * I i x + a x * deriv (I i) x := by
      have h := hp.deriv
      change deriv (fun y => a y * I i y) x = _ at h
      simpa [f] using h
    rw [hcontact'] at hproduct
    rw [hcontact'] at hsource
    have hle : (deriv a x * I i x + a x * deriv (I i) x)/2 ≤ 0 :=
      hproduct.trans hsource
    calc
      deriv (f i) x = deriv a x * I i x + a x * deriv (I i) x := hformula
      _ ≤ 0 := by linarith
  have hZslope : ∀ᵐ x, x ∈ uIcc 0 t → 1 < Z x → deriv Z x ≤ 0 :=
    finite_max_deriv_nonpos_ae f hZAC hcoord hcontactBound
  have hZslopeIcc : ∀ᵐ x, x ∈ Icc 0 t → 1 < Z x → deriv Z x ≤ 0 := by
    filter_upwards [hZslope] with x hs hxI hxgt
    exact hs (by simpa [uIcc_of_le ht] using hxI) hxgt
  have hZbound : Z t ≤ 1 :=
    ac_barrier_of_deriv ht Z hZAC (by rw [hZ0]; norm_num) hZslopeIcc
  intro i
  have hle : a t * I i t ≤ Z t := by
    dsimp [Z, f]
    exact Finset.le_sup' (f := fun j => a t * I j t) (by simp)
  exact hle.trans hZbound

#print axioms max_contact_source_nonpos
#print axioms max_product_derivative_bound
#print axioms finite_max_ac
#print axioms finite_max_deriv_contact
#print axioms finite_max_deriv_nonpos_ae
#print axioms ac_barrier_of_deriv
#print axioms coordinate_product_cap
end
end Landau.Sharp
