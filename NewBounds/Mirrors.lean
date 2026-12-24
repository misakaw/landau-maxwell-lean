module

public import NewBounds.Compare

@[expose] public section

/-! Invariance of a weak solution and its regularizations under orthogonal
linear maps. The input only concerns the initial law. -/

namespace Landau.Velocity.Round
open MeasureTheory Set
open scoped ENNReal ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
variable {d : ℕ} {μ : Measure (Space d)} {ν : Curve d} {t : ℝ}

def Invariant (μ : Measure (Space d)) : Prop :=
  ∀ P : Similarity d, P.offset = 0 → P.factor = 1 → P.image 1 μ = μ

theorem of_radial {ρ : Space d → ℝ}
    (h : ∀ x y, r2 x = r2 y → ρ x = ρ y) : Invariant (densityMeasure ρ) := by
  intro P hz hp
  have hu : P.density 1 ρ = ρ := by
    funext x
    rw [Similarity.density,Similarity.unit_jac hp,one_mul,one_mul]
    apply h
    rw [Similarity.act,show P.symm.offset = 0 by simp [Similarity.symm,hz],
      add_zero,P.symm.square]
    simp [Similarity.symm,hp]
  rw [← P.density_image zero_lt_one,hu]

theorem Invariant.standard (h : Invariant μ) (hn : Normalized μ) : Standard μ := by
  obtain ⟨P,hz,hp,hu⟩ := hn.axes
  rwa [h P hz hp] at hu

theorem Invariant.flow (h₀ : Invariant (ν 0)) (h : Weak ν)
    (hn : Normalized (ν 0)) (ht : 0 ≤ t) : Invariant (ν t) := by
  intro P hz hp
  have he : P.path 1 ν 0 = ν 0 := by rw [Similarity.path,one_mul,h₀ P hz hp]
  have hu := (h₀.standard hn).unique (h.image_path P zero_lt_one) h he rfl ht
  rwa [Similarity.path,one_mul] at hu

def ConstantOnSpheres (u : Space d → ℝ) : Prop :=
  ∀ P : Similarity d, P.offset = 0 → P.factor = 1 → u ∘ P.act = u

theorem Invariant.mix (h : Invariant μ) (r s : ℝ) : ConstantOnSpheres (logMix μ r s) := by
  intro P hz hp
  funext x
  have he := P.image_integral zero_lt_one μ (kernel r s (P.act x))
  rw [h P hz hp,one_mul] at he
  simp only [Function.comp_apply,logMix,Velocity.mix,he]
  congr 1
  apply integral_congr_ae
  refine ae_of_all _ fun y => ?_
  simp only [kernel,Similarity.act,hz,add_zero,← map_smul,← map_sub,gauss,P.square,hp,one_mul]

section Mirrors

private theorem vd_comm (x y : Space d) : vdot x y = vdot y x := by
  simp [vdot,mul_comm]

private theorem vd_add (x y z : Space d) : vdot x (y+z) = vdot x y + vdot x z := by
  simp [vdot,mul_add,Finset.sum_add_distrib]

private theorem vd_sub (x y z : Space d) : vdot x (y-z) = vdot x y - vdot x z := by
  simp [vdot,mul_sub,Finset.sum_sub_distrib]

private theorem vd_scale (x y : Space d) (r : ℝ) : vdot x (r • y) = r * vdot x y := by
  simpa using vdot_smul x y 1 r

variable (z : Space d)

def mirrorAt (x : Space d) := x - (2*vdot z x / vdot z z) • z

theorem square_ne (hz : z ≠ 0) : vdot z z ≠ 0 := by
  exact mt dotProduct_self_eq_zero.mp hz

theorem mirror_invol (hz : z ≠ 0) (x : Space d) : mirrorAt z (mirrorAt z x) = x := by
  have hn := square_ne z hz
  unfold mirrorAt
  rw [vd_sub,vd_scale]
  ext i
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  field_simp
  ring

def mirrorLinear (hz : z ≠ 0) : Space d ≃ₗ[ℝ] Space d where
  toFun := mirrorAt z
  invFun := mirrorAt z
  left_inv := mirror_invol z hz
  right_inv := mirror_invol z hz
  map_add' x y := by
    unfold mirrorAt
    rw [vd_add]
    ext i
    simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  map_smul' c x := by
    change mirrorAt z (c • x) = c • mirrorAt z x
    unfold mirrorAt
    rw [vd_scale]
    ext i
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring

def mirror (hz : z ≠ 0) : Similarity d where
  L := (mirrorLinear z hz).toContinuousLinearEquiv
  factor := 1
  offset := 0
  pos := zero_lt_one
  dot x y := by
    change vdot (mirrorAt z x) (mirrorAt z y) = _
    have hn := square_ne z hz
    unfold mirrorAt
    rw [vd_sub,vd_scale,vd_comm _ y,vd_sub,vd_scale,vd_comm (x - _) z,vd_sub,vd_scale,
      vd_comm y x,vd_comm y z]
    field_simp
    ring

theorem mirror_apply (hz : z ≠ 0) (x : Space d) : (mirror z hz).act x = mirrorAt z x := by
  change mirrorAt z x + 0 = _
  exact add_zero _

theorem mirror_neg (hz : z ≠ 0) : (mirror z hz).L z = -z := by
  change mirrorAt z z = _
  rw [mirrorAt,mul_div_cancel_right₀ _ (square_ne z hz),two_smul]
  abel

end Mirrors

theorem Invariant.equal_diagonal (h : Invariant μ) (i j : Fin d) :
    diagonal μ i = diagonal μ j := by
  by_cases he : i = j
  · rw [he]
  have hn : e i - e j ≠ 0 := by
    intro h'
    have ht := congrFun h' i
    simp [e,Ne.symm he] at ht
  let P := mirror (e i - e j) hn
  have ha (x : Space d) : P.act x i = x j := by
    rw [mirror_apply,mirrorAt,vd_comm _ x,vd_sub,vdot_basis,vdot_basis,
      vd_sub,vdot_basis,vdot_basis]
    simp [e,he,Ne.symm he]
    ring
  have hi := P.image_integral zero_lt_one μ (fun x => x i * x i)
  rw [h P rfl rfl,one_mul] at hi
  simp only [ha] at hi
  exact hi

theorem Invariant.isotropic (h : Invariant μ) (hn : Normalized μ) (hd : 2 ≤ d) :
    Isotropic μ := by
  refine ⟨h.standard hn, fun i => ?_⟩
  have he : diagonal μ = fun _ => diagonal μ i := funext fun j => h.equal_diagonal j i
  have ht := hn.trace
  rw [he,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at ht
  have hpos : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  exact mul_left_cancel₀ hpos.ne' (ht.trans (mul_one _).symm)

theorem ConstantOnSpheres.tangent {u : Space d → ℝ} (h : ConstantOnSpheres u)
    (hs : ContDiff ℝ ∞ u) (x v : Space d) (hv : vdot x v = 0) :
    fderiv ℝ u x v = 0 := by
  by_cases hz : v = 0
  · rw [hz,map_zero]
  let P := mirror v hz
  have hx : P.act x = x := by rw [mirror_apply,mirrorAt,vd_comm,hv]; simp
  have hi := ((hs.differentiable (by simp) _).hasFDerivAt.comp x (P.hasFDeriv x)).fderiv
  rw [h P rfl rfl,hx] at hi
  have he := DFunLike.congr_fun hi v
  change fderiv ℝ u x v = fderiv ℝ u x (P.L v) at he
  rw [mirror_neg,map_neg] at he
  linarith

theorem ConstantOnSpheres.spin {u : Space d → ℝ} (h : ConstantOnSpheres u)
    (hs : ContDiff ℝ ∞ u) (i j : Fin d) : rot i j u = 0 := by
  funext x
  have he := h.tangent hs x (x i • e j - x j • e i) (by
    rw [vd_sub,vd_scale,vd_scale,vdot_basis,vdot_basis,mul_comm,sub_self])
  rw [map_sub,map_smul,map_smul] at he
  exact he

end
end Landau.Velocity.Round
