module
public import Sharp.AngleMix28Integrability
public import Sharp.Arc28Neighborhood
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Filter Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Arc

open AngleMix

namespace Sym

theorem coord_abs_le_base (X : Point2) (j : Fin 2) :
    |X j| ≤ 1 + r2 X := by
  exact Landau.Velocity.coord_bound j X

theorem coord_abs_le_norm (Y : Point2) (j : Fin 2) :
    |Y j| ≤ ‖Y‖ := by
  simpa only [Real.norm_eq_abs] using (norm_le_pi_norm Y j)

theorem score_abs_bound_of_coefficients
    (P : Sym) (Y X : Point2) {K L : ℝ}
    (_hK : 0 ≤ K) (hL : 0 ≤ L)
    (hprec : |P.prec.a| + |P.prec.b| + |P.prec.c| ≤ K)
    (hY : ‖Y‖ ≤ L) (j : Fin 2) :
    |P.score Y X j| ≤ 2 * K * (1 + L) * (1 + r2 X) := by
  have hbase : 1 ≤ 1 + r2 X := by have hr := r2_nonneg X; linarith
  have hY0 : |Y 0| ≤ L := (coord_abs_le_norm Y 0).trans hY
  have hY1 : |Y 1| ≤ L := (coord_abs_le_norm Y 1).trans hY
  have hdiff0 : |X 0 - Y 0| ≤ (1+L)*(1+r2 X) := by
    calc
      |X 0 - Y 0| ≤ |X 0| + |Y 0| := abs_sub _ _
      _ ≤ (1+r2 X) + L := add_le_add (coord_abs_le_base X 0) hY0
      _ ≤ (1+L)*(1+r2 X) := by nlinarith [mul_le_mul_of_nonneg_left hbase hL]
  have hdiff1 : |X 1 - Y 1| ≤ (1+L)*(1+r2 X) := by
    calc
      |X 1 - Y 1| ≤ |X 1| + |Y 1| := abs_sub _ _
      _ ≤ (1+r2 X) + L := add_le_add (coord_abs_le_base X 1) hY1
      _ ≤ (1+L)*(1+r2 X) := by nlinarith [mul_le_mul_of_nonneg_left hbase hL]
  have hpa : |P.prec.a| ≤ K := by
    have hb := abs_nonneg P.prec.b
    have hc := abs_nonneg P.prec.c
    linarith
  have hpb : |P.prec.b| ≤ K := by
    have ha := abs_nonneg P.prec.a
    have hc := abs_nonneg P.prec.c
    linarith
  have hpc : |P.prec.c| ≤ K := by
    have ha := abs_nonneg P.prec.a
    have hb := abs_nonneg P.prec.b
    linarith
  have hmulA : |P.prec.a| * |X 0 - Y 0| ≤ K*(1+L)*(1+r2 X) := by
    calc
      abs (P.prec.a) * abs (X 0 - Y 0) ≤ abs (P.prec.a)*((1+L)*(1+r2 X)) :=
        mul_le_mul_of_nonneg_left hdiff0 (abs_nonneg _)
      _ ≤ K*((1+L)*(1+r2 X)) := mul_le_mul_of_nonneg_right hpa (by positivity)
      _ = K*(1+L)*(1+r2 X) := by ring
  have hmulB : |P.prec.b| * |X 1 - Y 1| ≤ K*(1+L)*(1+r2 X) := by
    calc
      abs (P.prec.b) * abs (X 1 - Y 1) ≤ abs (P.prec.b)*((1+L)*(1+r2 X)) :=
        mul_le_mul_of_nonneg_left hdiff1 (abs_nonneg _)
      _ ≤ K*((1+L)*(1+r2 X)) := mul_le_mul_of_nonneg_right hpb (by positivity)
      _ = K*(1+L)*(1+r2 X) := by ring
  have hmulB0 : |P.prec.b| * |X 0 - Y 0| ≤ K*(1+L)*(1+r2 X) := by
    calc
      abs (P.prec.b) * abs (X 0 - Y 0) ≤ abs (P.prec.b)*((1+L)*(1+r2 X)) :=
        mul_le_mul_of_nonneg_left hdiff0 (abs_nonneg _)
      _ ≤ K*((1+L)*(1+r2 X)) := mul_le_mul_of_nonneg_right hpb (by positivity)
      _ = K*(1+L)*(1+r2 X) := by ring
  have hmulC1 : |P.prec.c| * |X 1 - Y 1| ≤ K*(1+L)*(1+r2 X) := by
    calc
      abs (P.prec.c) * abs (X 1 - Y 1) ≤ abs (P.prec.c)*((1+L)*(1+r2 X)) :=
        mul_le_mul_of_nonneg_left hdiff1 (abs_nonneg _)
      _ ≤ K*((1+L)*(1+r2 X)) := mul_le_mul_of_nonneg_right hpc (by positivity)
      _ = K*(1+L)*(1+r2 X) := by ring
  fin_cases j
  · change |P.prec.a*(X 0-Y 0)+P.prec.b*(X 1-Y 1)| ≤ _
    calc
      |P.prec.a * (X 0-Y 0) + P.prec.b * (X 1-Y 1)| ≤
          |P.prec.a * (X 0-Y 0)| + |P.prec.b * (X 1-Y 1)| := abs_add_le _ _
      _ = abs (P.prec.a)*abs (X 0-Y 0) + abs (P.prec.b)*abs (X 1-Y 1) := by simp [abs_mul]
      _ ≤ K*(1+L)*(1+r2 X)+K*(1+L)*(1+r2 X) := add_le_add hmulA hmulB
      _ = 2*K*(1+L)*(1+r2 X) := by ring
  · change |P.prec.b*(X 0-Y 0)+P.prec.c*(X 1-Y 1)| ≤ _
    calc
      |P.prec.b * (X 0-Y 0) + P.prec.c * (X 1-Y 1)| ≤
          |P.prec.b * (X 0-Y 0)| + |P.prec.c * (X 1-Y 1)| := abs_add_le _ _
      _ = abs (P.prec.b)*abs (X 0-Y 0) + abs (P.prec.c)*abs (X 1-Y 1) := by simp [abs_mul]
      _ ≤ K*(1+L)*(1+r2 X)+K*(1+L)*(1+r2 X) := add_le_add hmulB0 hmulC1
      _ = 2*K*(1+L)*(1+r2 X) := by ring

/-- The covariance and mean bounds supplied by `Arc.local_uniform` imply a
common radial Gaussian tail, with explicit rate and prefactor. -/
theorem Pos.normal_gaussianEnvelope_bound
    {P : Sym} (hp : P.Pos) (Y : Point2) {δ M : ℝ}
    (hδ : 0 < δ) (hM : 1 ≤ M) (hdet : δ ≤ P.det)
    (hcoef : |P.a| + |P.b| + |P.c| + ‖Y‖ ≤ M) :
    ∀ X, ‖P.normal Y X‖ ≤
      (Real.sqrt δ)⁻¹ * (((Real.sqrt (Real.pi * 2))⁻¹ ^ 2) * Real.exp M) *
        Real.exp (-(1/(4*M))*r2 X) := by
  have hMpos : 0 < M := by linarith
  have hC : P.a + P.c ≤ M := by
    have ha := le_abs_self P.a
    have hc := le_abs_self P.c
    have hb := abs_nonneg P.b
    have hy := norm_nonneg Y
    linarith
  have hcp : 0 < P.c := by
    have hdetEq : P.a * P.c = P.det + P.b^2 := by
      simp only [Sym.det]
      ring
    have hsum : 0 < P.det + P.b^2 := add_pos_of_pos_of_nonneg hp.2 (sq_nonneg _)
    exact pos_of_mul_pos_right (hdetEq ▸ hsum) hp.1.le
  have htracePos : 0 < P.a + P.c := add_pos hp.1 hcp
  let K : ℝ := (Real.sqrt (Real.pi * 2))⁻¹ ^ 2
  let rate : ℝ := 1 / (4 * M)
  let amp : ℝ := (Real.sqrt δ)⁻¹ * (K * Real.exp M)
  intro X
  let Q : ℝ := P.prec.form (X 0 - Y 0) (X 1 - Y 1)
  have htrace : r2 (X - Y) ≤ (P.a + P.c) * Q := by
    simpa [Q, r2, Fin.sum_univ_two, Pi.sub_apply] using
      Pos.trace_lower hp (X 0 - Y 0) (X 1 - Y 1)
  have hQnonneg : 0 ≤ Q := by
    by_contra hq
    have hq' : Q < 0 := lt_of_not_ge hq
    have hneg := mul_neg_of_pos_of_neg htracePos hq'
    have hnonneg : 0 ≤ r2 (X - Y) := r2_nonneg _
    linarith
  have htraceBound : r2 (X - Y) ≤ M * Q := by
    exact htrace.trans (mul_le_mul_of_nonneg_right hC hQnonneg)
  have hsumVec : (X - Y) - (-Y) = X := by
    ext j
    simp
  have hrad : r2 X ≤ 2 * (r2 (X - Y) + r2 Y) := by
    calc
      r2 X = r2 ((X - Y) - (-Y)) := by rw [hsumVec]
      _ ≤ 2 * (r2 (X - Y) + r2 (-Y)) :=
        Landau.Velocity.Conservation.r2_sub_bound (X - Y) (-Y)
      _ = 2 * (r2 (X - Y) + r2 Y) := by simp [r2]
  have hYnorm : ‖Y‖ ≤ M := by
    have ha := abs_nonneg P.a
    have hb := abs_nonneg P.b
    have hc := abs_nonneg P.c
    linarith
  have hnormSq : ‖Y‖^2 ≤ M^2 := by
    nlinarith [sq_nonneg (M - ‖Y‖), hYnorm, hMpos.le, norm_nonneg Y]
  have hradY : r2 Y ≤ 2 * M^2 := by
    calc
      r2 Y ≤ (2 : ℝ) * ‖Y‖^2 := by
        simpa using (Landau.Velocity.Walk.r2_norm Y)
      _ ≤ 2 * M^2 := mul_le_mul_of_nonneg_left hnormSq (by norm_num)
  have hradX : r2 X ≤ 2 * M * Q + 4 * M^2 := by
    calc
      r2 X ≤ 2 * (r2 (X - Y) + r2 Y) := hrad
      _ ≤ 2 * (M * Q + 2 * M^2) := by gcongr
      _ = 2 * M * Q + 4 * M^2 := by ring
  have hmul : r2 X - 4 * M^2 ≤ 2 * M * Q := by linarith
  have hmul' : r2 X - 4 * M^2 ≤ Q * (2 * M) := by nlinarith [hmul]
  have hdiv : (r2 X - 4 * M^2) / (2 * M) ≤ Q :=
    (div_le_iff₀ (by positivity)).2 hmul'
  have hratio : (r2 X - 4 * M^2) / (2 * M) = r2 X / (2 * M) - 2 * M := by
    field_simp
    ring
  have hQlower : r2 X / (2 * M) - 2 * M ≤ Q := by rw [← hratio]; exact hdiv
  have hexpArg : -Q / 2 ≤ M - r2 X / (4 * M) := by
    have hhalf : r2 X / (4 * M) - M ≤ Q / 2 := by
      have hh := div_le_div_of_nonneg_right hQlower (by norm_num : 0 ≤ (2:ℝ))
      have hid : (r2 X / (2 * M) - 2 * M) / 2 = r2 X / (4 * M) - M := by
        field_simp
        ring
      rw [hid] at hh
      exact hh
    linarith
  have hexp : Real.exp (-Q / 2) ≤ Real.exp M * Real.exp (-rate * r2 X) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    dsimp [rate]
    rw [show M + -(1 / (4 * M)) * r2 X = M - r2 X / (4 * M) by ring]
    exact hexpArg
  have hsqrtδ : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ
  have hsqrtP : 0 < Real.sqrt P.det := Real.sqrt_pos.mpr hp.2
  have hsqrtOrd : Real.sqrt δ ≤ Real.sqrt P.det := Real.sqrt_le_sqrt hdet
  have hinv : (Real.sqrt P.det)⁻¹ ≤ (Real.sqrt δ)⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le hsqrtδ hsqrtOrd
  have hK : 0 ≤ K := by dsimp [K]; positivity
  calc
    ‖P.normal Y X‖ = P.normal Y X := Real.norm_of_nonneg (hp.normal_pos Y X).le
    _ = (Real.sqrt P.det)⁻¹ * (K * Real.exp (-Q / 2)) := by
      change (Real.sqrt P.det)⁻¹ *
        ((Real.sqrt (Real.pi * 2))⁻¹ ^ 2 *
          Real.exp (-P.prec.form (X 0 - Y 0) (X 1 - Y 1) / 2)) = _
      rfl
    _ ≤ (Real.sqrt δ)⁻¹ * (K * Real.exp (-Q / 2)) :=
      mul_le_mul_of_nonneg_right hinv (mul_nonneg hK (Real.exp_nonneg _))
    _ ≤ (Real.sqrt δ)⁻¹ * (K * (Real.exp M * Real.exp (-rate * r2 X))) := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hsqrtδ.le)
      exact mul_le_mul_of_nonneg_left hexp hK
    _ = amp * Real.exp (-rate * r2 X) := by
      dsimp [amp]
      ring
theorem Pos.normal_gaussianEnvelope
    {P : Sym} (hp : P.Pos) (Y : Point2) {δ M : ℝ}
    (hδ : 0 < δ) (hM : 1 ≤ M) (hdet : δ ≤ P.det)
    (hcoef : |P.a| + |P.b| + |P.c| + ‖Y‖ ≤ M) :
    HasGaussianEnvelope (P.normal Y) := by
  refine ⟨1/(4*M), (Real.sqrt δ)⁻¹ *
    (((Real.sqrt (Real.pi * 2))⁻¹ ^ 2) * Real.exp M), by positivity, by positivity, ?_⟩
  exact Pos.normal_gaussianEnvelope_bound hp Y hδ hM hdet hcoef

end Sym

end Arc

end
end Landau.Sharp
