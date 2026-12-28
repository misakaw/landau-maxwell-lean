module
public import Sharp.AngleMix28PathDerivative
public import Sharp.Arc28Density
public import Sharp.Arc28Gram
public import Landau.GaussTerms
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Filter Topology
open scoped ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace AngleMix

variable {n : ℕ}

open Arc

/-- A pointwise Gaussian tail bound with a strictly positive decay rate. -/
def HasGaussianEnvelope (f : Point2 → ℝ) : Prop :=
  ∃ a C : ℝ, 0 < a ∧ 0 ≤ C ∧
    ∀ x, ‖f x‖ ≤ C * Real.exp (-a * r2 x)

/-- Polynomial growth measured in the squared Euclidean radius. -/
def HasPolynomialGrowth (f : Point2 → ℝ) (k : ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖f x‖ ≤ C * (1 + r2 x) ^ k

/-- Every fixed polynomial times a strictly decaying radial exponential is
Lebesgue integrable. This is the common tail step used for the three terms in
the finite Gaussian mixed-score derivative. -/
theorem integrable_of_polynomial_gaussian_bound
    (f : Point2 → ℝ) (k : ℕ) (a C : ℝ)
    (ha : 0 < a) (hC : 0 ≤ C)
    (hf : AEStronglyMeasurable f volume)
    (hbound : ∀ x, ‖f x‖ ≤ C * (1 + r2 x) ^ k * Real.exp (-a * r2 x)) :
    Integrable f volume := by
  let δ : ℝ := min 1 (a / (2 * ((k : ℝ) + 1)))
  have hδ : 0 < δ := by
    dsimp [δ]
    positivity
  have hδone : δ ≤ 1 := min_le_left _ _
  have hδa : δ ≤ a / (2 * ((k : ℝ) + 1)) := min_le_right _ _
  have hδinv : 1 ≤ δ⁻¹ := by
    by_contra hnot
    have hlt : δ⁻¹ < 1 := lt_of_not_ge hnot
    have hm := mul_lt_mul_of_pos_right hlt hδ
    rw [inv_mul_cancel₀ hδ.ne'] at hm
    nlinarith
  have hkδ : (k : ℝ) * δ ≤ a / 2 := by
    have hk : (k : ℝ) ≤ (k : ℝ) + 1 := by norm_num
    have hkpos : 0 < (k : ℝ) + 1 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hδa (show 0 ≤ (k : ℝ) by positivity)
    have htmp : (k : ℝ) * (a / (2 * ((k : ℝ) + 1))) ≤ a / 2 := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      field_simp
      nlinarith [ha, hk]
    exact (mul_le_mul_of_nonneg_left hδa (by positivity)).trans htmp
  have hpoly (x : Point2) :
      (1 + r2 x) ^ k ≤ (δ⁻¹) ^ k * Real.exp (((k : ℝ) * δ) * r2 x) := by
    have ht : 0 ≤ r2 x := r2_nonneg x
    have he := Real.add_one_le_exp (δ * r2 x)
    have hbase : 1 + r2 x ≤ δ⁻¹ * Real.exp (δ * r2 x) := by
      have hmul := mul_le_mul_of_nonneg_left he (inv_nonneg.mpr hδ.le)
      calc
        1 + r2 x ≤ δ⁻¹ + r2 x := by nlinarith [hδinv]
        _ = δ⁻¹ * (δ * r2 x) + δ⁻¹ * 1 := by
          field_simp [hδ.ne']
          ring
        _ ≤ δ⁻¹ * Real.exp (δ * r2 x) := by simpa [mul_add] using hmul
    have hp := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + r2 x) hbase k
    calc
      (1 + r2 x) ^ k ≤ (δ⁻¹ * Real.exp (δ * r2 x)) ^ k := hp
      _ = (δ⁻¹) ^ k * Real.exp (((k : ℝ) * δ) * r2 x) := by
        rw [mul_pow, ← Real.exp_natCast_mul]
        congr 1
        ring
  have hpoint (x : Point2) :
      ‖f x‖ ≤ (C * (δ⁻¹) ^ k) * Real.exp (-(a / 2) * r2 x) := by
    have htail :
        Real.exp (((k : ℝ) * δ) * r2 x) * Real.exp (-a * r2 x) ≤
          Real.exp (-(a / 2) * r2 x) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have ht := r2_nonneg x
      nlinarith [hkδ, ht]
    calc
      ‖f x‖ ≤ C * (1 + r2 x) ^ k * Real.exp (-a * r2 x) := hbound x
      _ ≤ C * ((δ⁻¹) ^ k * Real.exp (((k : ℝ) * δ) * r2 x)) *
            Real.exp (-a * r2 x) := by
          gcongr
          exact hpoly x
      _ = (C * (δ⁻¹) ^ k) *
            (Real.exp (((k : ℝ) * δ) * r2 x) * Real.exp (-a * r2 x)) := by ring
      _ ≤ (C * (δ⁻¹) ^ k) * Real.exp (-(a / 2) * r2 x) := by
          exact mul_le_mul_of_nonneg_left htail (by positivity)
  have hrad : Integrable (fun x : Point2 => Real.exp (-(a / 2) * r2 x)) volume :=
    integrable_radial_exp 2 (by positivity)
  have hdom : Integrable (fun x : Point2 =>
      (C * (δ⁻¹) ^ k) * Real.exp (-(a / 2) * r2 x)) volume :=
    hrad.const_mul (C * (δ⁻¹) ^ k)
  exact hdom.mono' hf (ae_of_all _ hpoint)

/-- A Gaussian envelope is integrable, independently of its explicit
normalization constant. -/
theorem HasGaussianEnvelope.integrable {f : Point2 → ℝ}
    (h : HasGaussianEnvelope f) (hf : AEStronglyMeasurable f volume) :
    Integrable f volume := by
  rcases h with ⟨a, C, ha, hC, hbound⟩
  have hbound' : ∀ x, ‖f x‖ ≤ C * (1 + r2 x) ^ 0 * Real.exp (-a * r2 x) := by
    intro x
    simpa using hbound x
  exact integrable_of_polynomial_gaussian_bound f 0 a C ha hC hf hbound'

/-- The determinant derivative of a covariance path in the trace-pairing
convention used by the Gaussian score. -/
theorem covarianceDet_hasDerivAt
    (P : ℝ → Arc.Sym) (B : Arc.Sym) (s : ℝ)
    (hP : Arc.TensorDeriv s P B) :
    HasDerivAt (fun q => (P q).det)
      (Arc.Sym.tracePair (P s).adj B) s := by
  have ha := hP.a
  have hb := hP.b
  have hc := hP.c
  have hsq0 := hb.mul hb
  have hsqFun : (fun q => (P q).b ^ 2) =
      (fun q => (P q).b * (P q).b) := by
    funext q
    ring
  have hsq1 := hsq0.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun q => congrFun hsqFun q)
  have hsq : HasDerivAt (fun q => (P q).b ^ 2)
      (2 * (P s).b * B.b) s := hsq1.congr_deriv (by ring)
  have hdet : HasDerivAt (fun q => (P q).a * (P q).c - (P q).b ^ 2)
      (B.a * (P s).c + (P s).a * B.c - 2 * (P s).b * B.b) s := by
    have hd0 := (ha.mul hc).sub hsq
    exact hd0.congr_deriv (by ring)
  have hfun : (fun q => (P q).det) =
      (fun q => (P q).a * (P q).c - (P q).b ^ 2) := by
    funext q
    simp only [Arc.Sym.det]
  have hvalue : B.a * (P s).c + (P s).a * B.c - 2 * (P s).b * B.b =
      Arc.Sym.tracePair (P s).adj B := by
    simp only [Arc.Sym.tracePair, Arc.Sym.adj]
    ring
  rw [hfun]
  exact hdet.congr_deriv hvalue

/-- Differentiating the precision quadratic form along a covariance and mean
path. The formula is the mixed Gaussian score identity before the density
normalization is differentiated. -/
theorem precisionQuadratic_hasDerivAt
    (P : ℝ → Arc.Sym) (Y : ℝ → Point2) (B : Arc.Sym) (m : Point2)
    (s : ℝ) (X : Point2)
    (hP : Arc.TensorDeriv s P B)
    (hY : ∀ j, HasDerivAt (fun q => Y q j) (m j) s)
    (hp : (P s).Pos) :
    HasDerivAt
      (fun q => (P q).prec.form (X 0 - Y q 0) (X 1 - Y q 1))
      (-B.form ((P s).score (Y s) X 0) ((P s).score (Y s) X 1)
        - 2 * dot2 m ((P s).score (Y s) X)) s := by
  let u : ℝ → ℝ := fun q => X 0 - Y q 0
  let v : ℝ → ℝ := fun q => X 1 - Y q 1
  let N : ℝ → ℝ := fun q =>
    (P q).c * u q * u q - 2 * ((P q).b * u q * v q) +
      (P q).a * v q * v q
  let P₀ : Arc.Sym := P s
  let u₀ : ℝ := u s
  let v₀ : ℝ := v s
  let dN : ℝ := B.c * u₀^2 - 2 * B.b * u₀ * v₀ + B.a * v₀^2 -
    2 * (P₀.c * u₀ * m 0 + P₀.a * v₀ * m 1 -
      P₀.b * (m 0 * v₀ + u₀ * m 1))
  let dD : ℝ := Arc.Sym.tracePair P₀.adj B
  have hu : HasDerivAt u (-(m 0)) s := by
    have huRaw := (hasDerivAt_const s (X 0)).sub (hY 0)
    have huEq : u = (fun _ : ℝ => X 0) - (fun q => Y q 0) := by
      funext q
      rfl
    have hu' := huRaw.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun q => congrFun huEq q)
    exact hu'.congr_deriv (by ring)
  have hv : HasDerivAt v (-(m 1)) s := by
    have hvRaw := (hasDerivAt_const s (X 1)).sub (hY 1)
    have hvEq : v = (fun _ : ℝ => X 1) - (fun q => Y q 1) := by
      funext q
      rfl
    have hv' := hvRaw.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun q => congrFun hvEq q)
    exact hv'.congr_deriv (by ring)
  have h1 : HasDerivAt (fun q => (P q).c * u q * u q)
      (B.c * u₀^2 - 2 * P₀.c * u₀ * m 0) s := by
    have hraw := (hP.c.mul hu).mul hu
    exact hraw.congr_deriv (by dsimp [P₀, u₀]; ring)
  have h2 : HasDerivAt (fun q => (P q).b * u q * v q)
      (B.b * u₀ * v₀ - P₀.b * m 0 * v₀ - P₀.b * u₀ * m 1) s := by
    have hraw := ((hP.b.mul hu).mul hv)
    exact hraw.congr_deriv (by dsimp [P₀, u₀, v₀]; ring)
  have h3 : HasDerivAt (fun q => (P q).a * v q * v q)
      (B.a * v₀^2 - 2 * P₀.a * v₀ * m 1) s := by
    have hraw := (hP.a.mul hv).mul hv
    exact hraw.congr_deriv (by dsimp [P₀, v₀]; ring)
  have hNraw := (h1.sub (h2.const_mul 2)).add h3
  have hNfun : N = (fun q => (P q).c * u q * u q -
      2 * ((P q).b * u q * v q) + (P q).a * v q * v q) := by
    rfl
  have hN : HasDerivAt N dN s := by
    have hN' := hNraw.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun q => congrFun hNfun q)
    exact hN'.congr_deriv (by dsimp [dN]; ring)
  have hD := covarianceDet_hasDerivAt P B s hP
  have hQfun :
      (fun q => (P q).prec.form (X 0 - Y q 0) (X 1 - Y q 1)) =
        (fun q => N q / (P q).det) := by
    funext q
    simp only [N, u, v, Arc.Sym.prec, Arc.Sym.adj, Arc.Sym.times,
      Arc.Sym.form, Arc.Sym.det]
    ring
  have hq0 : HasDerivAt (fun q => N q / (P q).det)
      ((dN * P₀.det - N s * dD) / P₀.det^2) s := by
    have hq := hN.div hD hp.2.ne'
    exact hq.congr_deriv (by simp [P₀, dD])
  have hq : HasDerivAt
      (fun q => (P q).prec.form (X 0 - Y q 0) (X 1 - Y q 1))
      ((dN * P₀.det - N s * dD) / P₀.det^2) s := by
    exact hq0.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun q => congrFun hQfun q)
  have hs0 : (P₀.score (Y s) X) 0 = P₀.prec.a * u₀ + P₀.prec.b * v₀ := by
    simp [Arc.Sym.score, u, v, u₀, v₀]
  have hs1 : (P₀.score (Y s) X) 1 = P₀.prec.b * u₀ + P₀.prec.c * v₀ := by
    simp [Arc.Sym.score, u, v, u₀, v₀]
  have hdetNe : (P s).a * (P s).c - (P s).b^2 ≠ 0 := by
    simpa [Arc.Sym.det] using hp.2.ne'
  have hqValue :
      (dN * P₀.det - N s * dD) / P₀.det^2 =
        -B.form (P₀.score (Y s) X 0) (P₀.score (Y s) X 1) -
          2 * dot2 m (P₀.score (Y s) X) := by
    simp only [dot2, Fin.sum_univ_two]
    rw [hs0, hs1]
    simp only [Arc.Sym.form]
    dsimp [dN, dD, N, u, v, P₀, u₀, v₀, Arc.Sym.tracePair,
      Arc.Sym.adj, Arc.Sym.prec, Arc.Sym.times]
    field_simp [hp.2.ne']
    simp only [Arc.Sym.det]
    ring
  exact hq.congr_deriv hqValue

/-- The actual two-dimensional Gaussian density has logarithmic path score
`dot2 m S + (B.form S - B.tracePair B Σ⁻¹)/2`. This is the concrete
component derivative used by the finite-mixture posterior calculus. -/
theorem normal_hasDerivAt
    (P : ℝ → Arc.Sym) (Y : ℝ → Point2) (B : Arc.Sym) (m : Point2)
    (s : ℝ) (X : Point2)
    (hP : Arc.TensorDeriv s P B)
    (hY : ∀ j, HasDerivAt (fun q => Y q j) (m j) s)
    (hp : (P s).Pos) :
    HasDerivAt (fun q => (P q).normal (Y q) X)
      ((P s).normal (Y s) X *
        (dot2 m ((P s).score (Y s) X) +
          (B.form ((P s).score (Y s) X 0) ((P s).score (Y s) X 1) -
            B.tracePair (P s).prec) / 2)) s := by
  let P₀ : Arc.Sym := P s
  let S₀ : Point2 := P₀.score (Y s) X
  let qD : ℝ := -B.form (S₀ 0) (S₀ 1) - 2 * dot2 m S₀
  let dD : ℝ := Arc.Sym.tracePair P₀.adj B
  let K : ℝ := (Real.sqrt (Real.pi * 2))⁻¹ ^ 2
  have hD := covarianceDet_hasDerivAt P B s hP
  have hQ := precisionQuadratic_hasDerivAt P Y B m s X hP hY hp
  have htrace : dD / P₀.det = Arc.Sym.tracePair B P₀.prec := by
    dsimp [dD, P₀]
    simp only [Arc.Sym.tracePair, Arc.Sym.prec, Arc.Sym.adj, Arc.Sym.times]
    field_simp [hp.2.ne']
  have hroot := hD.sqrt hp.2.ne'
  have hsqrt : 0 < Real.sqrt P₀.det := Real.sqrt_pos.mpr hp.2
  have hinvRoot : HasDerivAt (fun q => (Real.sqrt ((P q).det))⁻¹)
      ((Real.sqrt P₀.det)⁻¹ * (-(dD / (2 * P₀.det)))) s := by
    have hrootDeriv : HasDerivAt (fun q => Real.sqrt ((P q).det))
        (dD / (2 * Real.sqrt P₀.det)) s := by
      exact hroot.congr_deriv (by simp [dD, P₀])
    have hinv := hrootDeriv.inv hsqrt.ne'
    exact hinv.congr_deriv (by
      dsimp [P₀]
      rw [Real.sq_sqrt hp.2.le]
      field_simp [hp.2.ne']
      )
  have hArg : HasDerivAt
      (fun q => -((P q).prec.form (X 0 - Y q 0) (X 1 - Y q 1)) / 2)
      (-(qD / 2)) s := by
    have h := hQ.const_mul (-(1/2 : ℝ))
    have hfunArg : (fun q => -((P q).prec.form (X 0 - Y q 0) (X 1 - Y q 1)) / 2) =
        (fun q => (-(1/2 : ℝ)) * (P q).prec.form (X 0 - Y q 0) (X 1 - Y q 1)) := by
      funext q
      ring
    have h' := h.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun q => congrFun hfunArg q)
    exact h'.congr_deriv (by dsimp [qD, S₀, P₀]; ring)
  have hExp : HasDerivAt
      (fun q => Real.exp (-((P q).prec.form (X 0 - Y q 0) (X 1 - Y q 1)) / 2))
      (Real.exp (-(P₀.prec.form (X 0 - Y s 0) (X 1 - Y s 1)) / 2) * (-(qD/2))) s :=
    hArg.exp
  have hK : HasDerivAt (fun _ : ℝ => K) 0 s := hasDerivAt_const s K
  have hProd := hinvRoot.mul (hK.mul hExp)
  have hcoef : -(dD / (2 * P₀.det)) - qD / 2 =
      dot2 m S₀ + (B.form (S₀ 0) (S₀ 1) - Arc.Sym.tracePair B P₀.prec) / 2 := by
    rw [show dD / (2 * P₀.det) = (dD / P₀.det) / 2 by field_simp [hp.2.ne']]
    rw [htrace]
    dsimp [qD]
    ring
  have hvalue :
      (Real.sqrt P₀.det)⁻¹ * (-(dD / (2 * P₀.det))) *
          (((fun _ : ℝ => K) * fun q =>
            Real.exp (-((P q).prec.form (X 0 - Y q 0) (X 1 - Y q 1)) / 2)) s) +
        (Real.sqrt (P s).det)⁻¹ *
          (0 * Real.exp (-((P s).prec.form (X 0 - Y s 0) (X 1 - Y s 1)) / 2) +
            K * (Real.exp (-((P s).prec.form (X 0 - Y s 0) (X 1 - Y s 1)) / 2) * (-(qD / 2)))) =
      P₀.normal (Y s) X *
        (dot2 m S₀ + (B.form (S₀ 0) (S₀ 1) - Arc.Sym.tracePair B P₀.prec) / 2) := by
    calc
      _ = (Real.sqrt P₀.det)⁻¹ *
          (K * Real.exp (-(P₀.prec.form (X 0 - Y s 0) (X 1 - Y s 1)) / 2)) *
            (-(dD / (2 * P₀.det)) - qD / 2) := by
          simp only [Pi.mul_apply]
          dsimp [P₀]
          ring
      _ = _ := by
        rw [hcoef]
        dsimp [Arc.Sym.normal, K, P₀, S₀]

  have hfinal := hProd.congr_deriv hvalue
  have hfun : (fun q => (P q).normal (Y q) X) =
      (fun q => (Real.sqrt ((P q).det))⁻¹ *
        (K * Real.exp (-((P q).prec.form (X 0 - Y q 0) (X 1 - Y q 1)) / 2))) := by
    funext q
    simp only [Arc.Sym.normal, K]
  exact hfinal.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun q => congrFun hfun q)

/-- The covariance-path derivative in the exact `Arc.Sym.logSpeed` interface
used by the finite tree family. -/
theorem normal_hasDerivAt_logSpeed
    (P : ℝ → Arc.Sym) (Y : ℝ → Point2) (B : Arc.Sym) (m : Point2)
    (s : ℝ) (X : Point2)
    (hP : Arc.TensorDeriv s P B)
    (hY : ∀ j, HasDerivAt (fun q => Y q j) (m j) s)
    (hp : (P s).Pos) :
    HasDerivAt (fun q => (P q).normal (Y q) X)
      ((P s).normal (Y s) X * (P s).logSpeed B (Y s) m X) s := by
  simpa [Arc.Sym.logSpeed] using normal_hasDerivAt P Y B m s X hP hY hp

/-- The same component derivative expressed through the affine-Gaussian score
quadratic used in `ScoreMom28`. -/
theorem normal_hasDerivAt_scoreQuadratic
    (P : ℝ → Arc.Sym) (Y : ℝ → Point2) (B : Arc.Sym) (m : Point2)
    (s : ℝ) (X : Point2)
    (hP : Arc.TensorDeriv s P B)
    (hY : ∀ j, HasDerivAt (fun q => Y q j) (m j) s)
    (hp : (P s).Pos) :
    HasDerivAt (fun q => (P q).normal (Y q) X)
      ((P s).normal (Y s) X *
        ScoreMom28.scoreQuadratic (P s).factor (Y s) m B X) s := by
  have h := normal_hasDerivAt_logSpeed P Y B m s X hP hY hp
  have hq := congrFun (Arc.Sym.Pos.quadratic hp (Y s) m B) X
  simpa only [← hq] using h

end AngleMix

end
end Landau.Sharp
