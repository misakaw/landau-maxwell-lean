module
public import Landau.WeakImage
public import Landau.LinearLaw

@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory
open Landau.Angular
open scoped ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ}

def transverseRadiusSq (axis : Fin d) (x : Space d) : ℝ :=
  ∑ i ∈ Finset.univ.erase axis, x i ^ 2

def TransverseInvariant (axis : Fin d) (f : Space d → ℝ) : Prop :=
  ∀ i j, i ≠ axis → j ≠ axis → ∀ x, rot i j f x = 0

def transverseSpinPart (axis : Fin d) (f : Space d → ℝ) (x : Space d) : ℝ :=
  ∑ i ∈ Finset.univ.erase axis,
    ∑ j ∈ Finset.univ.erase axis, rot i j (rot i j f) x

def coordinateLaplacian (M : Fin d → ℝ) (f : Space d → ℝ) (x : Space d) : ℝ :=
  ∑ k, M k * D k (D k f) x

def spinCasimir (f : Space d → ℝ) (x : Space d) : ℝ :=
  half (fun k l => rot k l (rot k l f) x)

private theorem D2_rot {f : Space d → ℝ} (i j k : Fin d)
    (hf : ContDiff ℝ ∞ f) (x : Space d) :
    D k (D k (rot i j f)) x =
      rot i j (D k (D k f)) x +
        2*(if k=i then (1:ℝ) else 0)*D k (D j f) x -
        2*(if k=j then (1:ℝ) else 0)*D k (D i f) x := by
  have hfun : (fun z => D k (rot i j f) z) =
      (fun z => rot i j (D k f) z +
        (if k=i then (1:ℝ) else 0)*D j f z -
        (if k=j then (1:ℝ) else 0)*D i f z) := by
    funext z
    exact D_rot i j k z hf
  have hd := congrArg (fun g : Space d → ℝ => D k g x) hfun
  simp (disch := fun_prop) only [D_sub,D_add,D_mul,D_const,zero_mul,zero_add] at hd
  rw [D_rot i j k x (smooth_D k hf)] at hd
  rw [D_comm j k x hf,D_comm i k x hf] at hd
  nlinarith

private theorem rot_coordinateLaplacian_sum {f : Space d → ℝ} (M : Fin d → ℝ)
    (i j : Fin d) (hf : ContDiff ℝ ∞ f) (x : Space d) :
    rot i j (fun y => coordinateLaplacian M f y) x =
      ∑ k, M k * rot i j (fun y => D k (D k f) y) x := by
  unfold rot coordinateLaplacian
  rw [D_sum j x Finset.univ (fun k y => M k * D k (D k f) y)
    (by intro k hk; fun_prop)]
  rw [D_sum i x Finset.univ (fun k y => M k * D k (D k f) y)
    (by intro k hk; fun_prop)]
  simp_rw [D_mul _ x contDiff_const (smooth_D _ (smooth_D _ hf)),D_const,
    zero_mul,zero_add]
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  ring

theorem coordinateLaplacian_rot_commute {f : Space d → ℝ}
    (M : Fin d → ℝ) (i j : Fin d) (hf : ContDiff ℝ ∞ f)
    (hM : M i = M j) (x : Space d) :
    rot i j (fun y => coordinateLaplacian M f y) x =
      coordinateLaplacian M (rot i j f) x := by
  rw [rot_coordinateLaplacian_sum M i j hf x]
  unfold coordinateLaplacian
  calc
    (∑ k, M k * rot i j (fun y => D k (D k f) y) x) =
        ∑ k, M k * (D k (D k (rot i j f)) x -
          2*(if k=i then (1:ℝ) else 0)*D k (D j f) x +
          2*(if k=j then (1:ℝ) else 0)*D k (D i f) x) := by
      apply Finset.sum_congr rfl
      intro k hk
      have hh := D2_rot i j k hf x
      linear_combination -(M k) * hh
    _ = (∑ k, M k * D k (D k (rot i j f)) x) -
          2*(M i * D i (D j f) x) +
          2*(M j * D j (D i f) x) := by
      simp_rw [mul_add,mul_sub]
      simp [Finset.sum_add_distrib,Finset.sum_sub_distrib,
        mul_ite,Finset.sum_ite_eq']
      ring
    _ = ∑ k, M k * D k (D k (rot i j f)) x := by
      rw [hM,D_comm j i x hf]
      ring

theorem spinCasimir_rot_commute {f : Space d → ℝ}
    (i j : Fin d) (hf : ContDiff ℝ ∞ f) (x : Space d) :
    rot i j (fun y => spinCasimir f y) x = spinCasimir (rot i j f) x := by
  have hsum :
      rot i j (fun y => ∑ k, ∑ l, rot k l (rot k l f) y) x =
        ∑ k, ∑ l, rot i j (fun y => rot k l (rot k l f) y) x := by
    change X (.inr (i,j)) (fun y => ∑ k, ∑ l, rot k l (rot k l f) y) x = _
    rw [X_sum (.inr (i,j)) Finset.univ
      (fun k y => ∑ l, rot k l (rot k l f) y) (by intro k hk; fun_prop) x]
    apply Finset.sum_congr rfl
    intro k hk
    exact X_sum (.inr (i,j)) Finset.univ
      (fun l y => rot k l (rot k l f) y) (by intro l hl; fun_prop) x
  have hcomm := casimir i j x hf
  rw [Landau.Angular.half_sub] at hcomm
  have hhalf : (fun y => (∑ k, ∑ l, rot k l (rot k l f) y) / 2) =
      (fun y => (2:ℝ)⁻¹ * ∑ k, ∑ l, rot k l (rot k l f) y) := by
    funext y
    ring
  calc
    rot i j (fun y => spinCasimir f y) x =
        half (fun k l => rot i j (rot k l (rot k l f)) x) := by
      unfold spinCasimir half
      rw [hhalf,rot_const_mul i j x (2:ℝ)⁻¹ (by fun_prop),hsum]
      ring
    _ = spinCasimir (rot i j f) x := by
      unfold spinCasimir
      unfold half at hcomm
      unfold half
      linarith

@[fun_prop] theorem smooth_coordinateLaplacian {f : Space d → ℝ}
    (M : Fin d → ℝ) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (coordinateLaplacian M f) := by
  unfold coordinateLaplacian
  fun_prop

@[fun_prop] theorem smooth_spinCasimir {f : Space d → ℝ}
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (spinCasimir f) := by
  unfold spinCasimir half
  fun_prop

private theorem backward_split {f : Space d → ℝ} (M : Fin d → ℝ) :
    (fun y => backward M f y) =
      (fun y => coordinateLaplacian M f y +
        (1/order d)*spinCasimir f y - euler f y) := by
  funext y
  unfold backward
  rw [laplace_weights (M:=M) (φ:=f) (v:=y)]
  rfl

theorem backward_rot_commute {f : Space d → ℝ}
    (M : Fin d → ℝ) (i j : Fin d) (hf : ContDiff ℝ ∞ f)
    (hM : M i = M j) (x : Space d) :
    rot i j (fun y => backward M f y) x =
      backward M (rot i j f) x := by
  rw [backward_split M]
  have hbr := congrFun (backward_split (M:=M) (f:=rot i j f)) x
  rw [hbr]
  rw [rot_sub i j x (by fun_prop) (smooth_euler hf)]
  rw [rot_add i j x (by fun_prop) (by fun_prop)]
  rw [rot_const_mul i j x (1/order d) (by fun_prop)]
  rw [coordinateLaplacian_rot_commute M i j hf hM x,
    spinCasimir_rot_commute i j hf x,rot_euler i j hf x]

def similarityImageCurve (P : Similarity d) (ν : Curve d) : Curve d :=
  fun t => P.image 1 (ν t)

private theorem similarityImage_secondIntegral (P : Similarity d)
    (hfactor : P.factor = 1) (hoffset : P.offset = 0)
    (μ : Measure (Space d)) :
    (∫ y, r2 y ∂P.image 1 μ) = ∫ x, r2 x ∂μ := by
  rw [P.image_integral zero_lt_one μ r2]
  have hnorm (x : Space d) : r2 (P.act x) = r2 x := by
    calc
      r2 (P.act x) = r2 (P.L x) := by simp [Similarity.act,hoffset]
      _ = P.factor*r2 x := P.square x
      _ = r2 x := by rw [hfactor]; ring
  have hfun : (fun x => r2 (P.act x)) = r2 := funext hnorm
  rw [hfun,one_mul]

theorem LinearLaw.similarityImage {M : ℝ → Fin d → ℝ} {ν : Curve d}
    (h : LinearLaw M ν) (P : Similarity d)
    (hfactor : P.factor = 1) (hoffset : P.offset = 0)
    (hinter : ∀ t φ, ContDiff ℝ ∞ φ →
      backward (M t) (φ ∘ P.act) = (backward (M t) φ) ∘ P.act) :
    LinearLaw M (similarityImageCurve P ν) where
  dim := h.dim
  prob t ht := by
    have hp := h.prob t ht
    change IsProbabilityMeasure (P.image 1 (ν t))
    constructor
    rw [P.image_univ]
    simp [hp.measure_univ]
  second t ht := by
    let _ := h.prob t ht
    change SecondMoments (P.image 1 (ν t))
    exact P.image_second 1 (h.second t ht)
  bounded b hb := by
    obtain ⟨C,hC⟩ := h.bounded b hb
    refine ⟨C,?_⟩
    intro t ht
    rw [similarityImageCurve,similarityImage_secondIntegral P hfactor hoffset]
    exact hC t ht
  cont φ hc hcompact := by
    have hcont := h.cont (φ ∘ P.act) (hc.comp P.continuous) (P.compact hcompact)
    apply hcont.congr
    intro t ht
    change pairing (P.image 1 (ν t)) φ = pairing (ν t) (φ ∘ P.act)
    rw [P.image_pairing zero_lt_one]
    simp
  equation φ hφ hcompact := by
    have heq := h.equation (φ ∘ P.act) (hφ.comp P.smooth) (P.compact hcompact)
    refine heq.congr_on ?_ ?_
    · intro t ht
      change pairing (ν t) (φ ∘ P.act) = pairing (P.image 1 (ν t)) φ
      rw [P.image_pairing zero_lt_one]
      simp
    · intro t ht
      change pairing (ν t) (backward (M t) (φ ∘ P.act)) =
        pairing (P.image 1 (ν t)) (backward (M t) φ)
      rw [P.image_pairing zero_lt_one]
      simpa using congrArg (pairing (ν t)) (hinter t φ hφ)

@[fun_prop] theorem transverseRadiusSq_smooth (axis : Fin d) :
    ContDiff ℝ ∞ (transverseRadiusSq axis) := by
  unfold transverseRadiusSq
  fun_prop

private theorem D_transverseRadiusSq (axis j : Fin d) (x : Space d) :
    D j (transverseRadiusSq axis) x = if j=axis then 0 else 2*x j := by
  have hcoord (k : Fin d) :
      D j (fun y : Space d => y k ^ 2) x =
        2*x k*(if j=k then (1:ℝ) else 0) := by
    rw [D_pow j x (by fun_prop) 2,D_coord]
    by_cases hjk : j=k <;> simp [hjk]
  by_cases hja : j=axis
  · subst j
    unfold transverseRadiusSq
    rw [D_sum axis x (Finset.univ.erase axis)
      (fun k y => y k ^ 2) (by intro k hk; fun_prop)]
    rw [ite_eq_left (show axis=axis from rfl)]
    change (∑ k ∈ Finset.univ.erase axis,
      D axis (fun y : Space d => y k ^ 2) x) = 0
    apply Finset.sum_eq_zero
    intro k hk
    have hka : k ≠ axis := (Finset.mem_erase.mp hk).1
    rw [hcoord k]
    simp [Ne.symm hka]
  · have hjmem : j ∈ Finset.univ.erase axis :=
      Finset.mem_erase.mpr ⟨hja,Finset.mem_univ j⟩
    unfold transverseRadiusSq
    rw [D_sum j x (Finset.univ.erase axis)
      (fun k y => y k ^ 2) (by intro k hk; fun_prop)]
    rw [Finset.sum_eq_single j]
    · rw [hcoord j]
      simp [hja]
    · intro k hk hkj
      rw [hcoord k]
      have hjk : j ≠ k := Ne.symm hkj
      simp [hjk]
    · intro hn
      exact False.elim (hn hjmem)

theorem rot_transverseRadiusSq (axis i j : Fin d)
    (hi : i ≠ axis) (hj : j ≠ axis) (x : Space d) :
    rot i j (transverseRadiusSq axis) x = 0 := by
  unfold rot
  rw [D_transverseRadiusSq axis j x,D_transverseRadiusSq axis i x]
  simp [hi,hj]
  ring

theorem transverseRadiusSq_invariant (axis : Fin d) :
    TransverseInvariant axis (transverseRadiusSq axis) := by
  intro i j hi hj x
  exact rot_transverseRadiusSq axis i j hi hj x

private theorem D_comp (G : ℝ → ℝ) (f : Space d → ℝ)
    (hG : ContDiff ℝ ∞ G) (hf : ContDiff ℝ ∞ f) (i : Fin d) (x : Space d) :
    D i (fun y => G (f y)) x = deriv G (f x)*D i f x := by
  have hc := (hG.differentiable (by simp) (f x)).hasDerivAt
    |>.comp_hasFDerivAt x (hf.differentiable (by simp) x).hasFDerivAt
    |>.fderiv
  have hc' : fderiv ℝ (G ∘ f) x = deriv G (f x) • fderiv ℝ f x := by
    simpa using hc
  dsimp [D]
  change fderiv ℝ (G ∘ f) x (e i) = _
  rw [hc']
  change deriv G (f x)*D i f x = _
  rfl

private theorem rot_comp (G : ℝ → ℝ) (f : Space d → ℝ)
    (hG : ContDiff ℝ ∞ G) (hf : ContDiff ℝ ∞ f) (i j : Fin d) (x : Space d) :
    rot i j (fun y => G (f y)) x = deriv G (f x)*rot i j f x := by
  unfold rot
  rw [D_comp G f hG hf j x,D_comp G f hG hf i x]
  ring

theorem transverseInvariant_comp (axis : Fin d) (G : ℝ → ℝ) (f : Space d → ℝ)
    (hG : ContDiff ℝ ∞ G) (hf : ContDiff ℝ ∞ f)
    (hInv : TransverseInvariant axis f) :
    TransverseInvariant axis (fun x => G (f x)) := by
  intro i j hi hj x
  rw [rot_comp G f hG hf i j x,hInv i j hi hj x,mul_zero]

theorem transverseInvariant_radialComp (axis : Fin d) (G : ℝ → ℝ)
    (hG : ContDiff ℝ ∞ G) :
    TransverseInvariant axis (fun x => G (transverseRadiusSq axis x)) := by
  exact transverseInvariant_comp axis G (transverseRadiusSq axis) hG
    (transverseRadiusSq_smooth axis) (transverseRadiusSq_invariant axis)

theorem transverseSpinPart_eq_zero (axis : Fin d) (f : Space d → ℝ)
    (hf : TransverseInvariant axis f) (x : Space d) :
    transverseSpinPart axis f x = 0 := by
  unfold transverseSpinPart
  apply Finset.sum_eq_zero
  intro i hi
  apply Finset.sum_eq_zero
  intro j hj
  have hi' : i ≠ axis := (Finset.mem_erase.mp hi).1
  have hj' : j ≠ axis := (Finset.mem_erase.mp hj).1
  have hzero : rot i j f = fun _ => 0 := funext fun y => hf i j hi' hj' y
  rw [hzero]
  simp [rot,D_const]

theorem transverseInvariant_add (axis : Fin d) {f g : Space d → ℝ}
    (hf : TransverseInvariant axis f) (hg : TransverseInvariant axis g)
    (hfc : ContDiff ℝ ∞ f) (hgc : ContDiff ℝ ∞ g) :
    TransverseInvariant axis (fun x => f x+g x) := by
  intro i j hi hj x
  rw [rot_add i j x hfc hgc,hf i j hi hj x,hg i j hi hj x]
  ring

theorem transverseInvariant_mul (axis : Fin d) {f g : Space d → ℝ}
    (hf : TransverseInvariant axis f) (hg : TransverseInvariant axis g)
    (hfc : ContDiff ℝ ∞ f) (hgc : ContDiff ℝ ∞ g) :
    TransverseInvariant axis (fun x => f x*g x) := by
  intro i j hi hj x
  rw [rot_mul i j x hfc hgc,hf i j hi hj x,hg i j hi hj x]
  ring

theorem transverseInvariant_exp (axis : Fin d) {f : Space d → ℝ}
    (hf : TransverseInvariant axis f) (hfc : ContDiff ℝ ∞ f) :
    TransverseInvariant axis (fun x => Real.exp (f x)) := by
  intro i j hi hj x
  rw [rot_exp i j x hfc,hf i j hi hj x]
  simp

theorem transverseInvariant_scaledRadius (axis : Fin d) (c : ℝ) :
    TransverseInvariant axis (fun x => c*transverseRadiusSq axis x) := by
  intro i j hi hj x
  have hscale :
      rot i j (fun y => c*transverseRadiusSq axis y) x =
        c*rot i j (transverseRadiusSq axis) x := by
    unfold rot
    rw [D_mul i x contDiff_const (transverseRadiusSq_smooth axis),
      D_mul j x contDiff_const (transverseRadiusSq_smooth axis),D_const,D_const]
    ring
  rw [hscale,rot_transverseRadiusSq axis i j hi hj x,mul_zero]

theorem transverseInvariant_expRadius (axis : Fin d) (c : ℝ) :
    TransverseInvariant axis
      (fun x => Real.exp (c*transverseRadiusSq axis x)) := by
  exact transverseInvariant_exp axis
    (transverseInvariant_scaledRadius axis c) (by fun_prop)

theorem reduced_clock_driver_rotation_cancel
    (q n R A N φ l D₀ k N₀' : ℝ)
    (hq : 0 < q) (hR : 0 ≤ R)
    (hN : N=q+R+A^2)
    (hN' : N₀'=-4*(n*R+A^2))
    (hclock : 2*N*(l-D₀)=-φ*N₀')
    (hk : k=-(A*Real.sqrt (q+R)/N)*
      (2-2*n*R/(q+R))*φ) :
    (l-2*φ-D₀)*A-k*Real.sqrt (q+R)=0 ∧
      (l-D₀-2*n*φ*R/(q+R))*Real.sqrt (q+R)+k*A=0 := by
  have hqR : 0 < q+R := add_pos_of_pos_of_nonneg hq hR
  have hNpos : 0 < N := by rw [hN]; positivity
  have hNne : N ≠ 0 := hNpos.ne'
  have hqRne : q+R ≠ 0 := hqR.ne'
  have hld : l-D₀=2*φ*(n*R+A^2)/N := by
    calc
      _ = (2*N*(l-D₀))/(2*N) := by field_simp [hNne]
      _ = (-φ*N₀')/(2*N) := by rw [hclock]
      _ = _ := by rw [hN']; field_simp [hNne]; ring
  have hsqrt : Real.sqrt (q+R)^2=q+R := Real.sq_sqrt hqR.le
  constructor
  · rw [hk]
    rw [show l-2*φ-D₀=(l-D₀)-2*φ by ring]
    rw [hld,hN]
    field_simp [hNpos.ne',hqR.ne']
    ring_nf
    rw [hsqrt]
    ring
  · rw [hk]
    rw [hld,hN]
    field_simp [hNpos.ne',hqR.ne']
    ring

#print axioms transverseSpinPart_eq_zero
#print axioms transverseRadiusSq_invariant
#print axioms transverseInvariant_expRadius
#print axioms coordinateLaplacian_rot_commute
#print axioms spinCasimir_rot_commute
#print axioms backward_rot_commute
#print axioms LinearLaw.similarityImage

end
end Landau.Sharp
