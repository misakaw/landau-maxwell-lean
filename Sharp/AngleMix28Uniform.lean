module
public import Sharp.AngleMix28Bounds
public import Sharp.Arc28Parameters
public import Sharp.Arc28Central
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Arc

open AngleMix

namespace Sym

theorem precision_coeff_bound {P : Sym} (hp : P.Pos) {δ C : ℝ}
    (hδ : 0 < δ) (hdet : δ ≤ P.det)
    (hbase : |P.a| + |P.b| + |P.c| ≤ C) :
    |P.prec.a| + |P.prec.b| + |P.prec.c| ≤ C / δ := by
  have hinv : 1/P.det ≤ 1/δ := one_div_le_one_div_of_le hδ hdet
  have haEq : P.prec.a = P.c/P.det := by
    change (1/P.det)*P.c = P.c/P.det
    ring
  have hbEq : P.prec.b = -P.b/P.det := by
    change (1/P.det)*(-P.b) = -P.b/P.det
    ring
  have hcEq : P.prec.c = P.a/P.det := by
    change (1/P.det)*P.a = P.a/P.det
    ring
  have ha : |P.prec.a| ≤ |P.c|/δ := by
    rw [haEq, abs_div, abs_of_pos hp.2]
    calc
      |P.c| / P.det = |P.c| * (1/P.det) := by ring
      _ ≤ |P.c| * (1/δ) := mul_le_mul_of_nonneg_left hinv (abs_nonneg _)
      _ = |P.c|/δ := by ring
  have hb : |P.prec.b| ≤ |P.b|/δ := by
    rw [hbEq, abs_div, abs_neg, abs_of_pos hp.2]
    calc
      |P.b| / P.det = |P.b| * (1/P.det) := by ring
      _ ≤ |P.b| * (1/δ) := mul_le_mul_of_nonneg_left hinv (abs_nonneg _)
      _ = |P.b|/δ := by ring
  have hc : |P.prec.c| ≤ |P.a|/δ := by
    rw [hcEq, abs_div, abs_of_pos hp.2]
    calc
      |P.a| / P.det = |P.a| * (1/P.det) := by ring
      _ ≤ |P.a| * (1/δ) := mul_le_mul_of_nonneg_left hinv (abs_nonneg _)
      _ = |P.a|/δ := by ring
  calc
    |P.prec.a| + |P.prec.b| + |P.prec.c| ≤ |P.c|/δ+|P.b|/δ+|P.a|/δ := by
      linarith [ha,hb,hc]
    _ = (|P.a|+|P.b|+|P.c|)/δ := by ring
    _ ≤ C/δ := div_le_div_of_nonneg_right hbase hδ.le

end Sym

namespace Bayes

theorem abs_tracePair_le (B H : Sym) {K L : ℝ}
    (hK : 0 ≤ K)
    (hB : |B.a|+|B.b|+|B.c| ≤ K)
    (hH : |H.a|+|H.b|+|H.c| ≤ L) :
    |B.tracePair H| ≤ 4*K*L := by
  have hBa : |B.a| ≤ K := by linarith [abs_nonneg B.b,abs_nonneg B.c]
  have hBb : |B.b| ≤ K := by linarith [abs_nonneg B.a,abs_nonneg B.c]
  have hBc : |B.c| ≤ K := by linarith [abs_nonneg B.a,abs_nonneg B.b]
  have hHa : |H.a| ≤ L := by linarith [abs_nonneg H.b,abs_nonneg H.c]
  have hHb : |H.b| ≤ L := by linarith [abs_nonneg H.a,abs_nonneg H.c]
  have hHc : |H.c| ≤ L := by linarith [abs_nonneg H.a,abs_nonneg H.b]
  have h0 : |B.a*H.a| ≤ K*L := by
    rw [abs_mul]
    exact (mul_le_mul hBa hHa (abs_nonneg _) hK).trans_eq (by ring)
  have h1 : |2*B.b*H.b| ≤ 2*K*L := by
    rw [show 2*B.b*H.b = (2:ℝ)*(B.b*H.b) by ring, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ)), abs_mul]
    nlinarith [mul_le_mul hBb hHb (abs_nonneg H.b) hK]
  have h2 : |B.c*H.c| ≤ K*L := by
    rw [abs_mul]
    exact (mul_le_mul hBc hHc (abs_nonneg _) hK).trans_eq (by ring)
  unfold Sym.tracePair
  calc
    |B.a*H.a+2*B.b*H.b+B.c*H.c| ≤
      |B.a*H.a|+|2*B.b*H.b|+|B.c*H.c| := by
        calc
          |B.a*H.a+2*B.b*H.b+B.c*H.c| ≤
              |B.a*H.a+2*B.b*H.b|+|B.c*H.c| := abs_add_le _ _
          _ ≤ |B.a*H.a|+|2*B.b*H.b|+|B.c*H.c| := by
              gcongr
              exact abs_add_le _ _
    _ ≤ K*L+2*K*L+K*L := add_le_add (add_le_add h0 h1) h2
    _ = 4*K*L := by ring

theorem abs_form_le (Bmat : Sym) (u v : ℝ) {K S : ℝ}
    (hK : 0 ≤ K) (hS : 0 ≤ S)
    (hB : |Bmat.a|+|Bmat.b|+|Bmat.c| ≤ K)
    (hu : |u| ≤ S) (hv : |v| ≤ S) :
    |Bmat.form u v| ≤ 4*K*S^2 := by
  have ha : |Bmat.a| ≤ K := by linarith [abs_nonneg Bmat.b,abs_nonneg Bmat.c]
  have hb : |Bmat.b| ≤ K := by linarith [abs_nonneg Bmat.a,abs_nonneg Bmat.c]
  have hc : |Bmat.c| ≤ K := by linarith [abs_nonneg Bmat.a,abs_nonneg Bmat.b]
  have huu : (abs u)^2 ≤ S^2 := pow_le_pow_left₀ (abs_nonneg u) hu 2
  have hvv : (abs v)^2 ≤ S^2 := pow_le_pow_left₀ (abs_nonneg v) hv 2
  have huv : (abs u)*(abs v) ≤ S^2 := by
    calc
      (abs u)*(abs v) ≤ S*(abs v) := mul_le_mul_of_nonneg_right hu (abs_nonneg _)
      _ ≤ S*S := mul_le_mul_of_nonneg_left hv hS
      _ = S^2 := by ring
  have h0 : |Bmat.a*u^2| ≤ K*S^2 := by
    rw [abs_mul, abs_pow]
    exact mul_le_mul ha huu (sq_nonneg _) hK
  have h1 : |2*Bmat.b*u*v| ≤ 2*K*S^2 := by
    have hm : (abs Bmat.b)*((abs u)*(abs v)) ≤ K*S^2 :=
      mul_le_mul hb huv (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hK
    calc
      |2*Bmat.b*u*v| = 2*((abs Bmat.b)*((abs u)*(abs v))) := by
        rw [show 2*Bmat.b*u*v = (2:ℝ)*Bmat.b*u*v by ring]
        simp only [abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ))]
        ring
      _ ≤ 2*(K*S^2) := mul_le_mul_of_nonneg_left hm (by norm_num)
      _ = 2*K*S^2 := by ring
  have h2 : |Bmat.c*v^2| ≤ K*S^2 := by
    rw [abs_mul, abs_pow]
    exact mul_le_mul hc hvv (sq_nonneg _) hK
  have htri : |Bmat.a*u^2+2*Bmat.b*u*v+Bmat.c*v^2| ≤
      |Bmat.a*u^2|+|2*Bmat.b*u*v|+|Bmat.c*v^2| := by
    calc
      |Bmat.a*u^2+2*Bmat.b*u*v+Bmat.c*v^2| ≤
          |Bmat.a*u^2+2*Bmat.b*u*v|+|Bmat.c*v^2| := abs_add_le _ _
      _ ≤ |Bmat.a*u^2|+|2*Bmat.b*u*v|+|Bmat.c*v^2| := by
          gcongr
          exact abs_add_le _ _
  unfold Sym.form
  calc
    |Bmat.a*u^2+2*Bmat.b*u*v+Bmat.c*v^2| ≤
        |Bmat.a*u^2|+|2*Bmat.b*u*v|+|Bmat.c*v^2| := htri
    _ ≤ K*S^2+2*K*S^2+K*S^2 := add_le_add (add_le_add h0 h1) h2
    _ = 4*K*S^2 := by ring

theorem score_abs_bound_of_parameters {P B : Sym} {Y m V W : Point2}
    {δ C : ℝ} (hδ : 0 < δ) (hC : 1 ≤ C)
    (hp : Parameters δ C P B Y m V W) (X : Point2) (j : Fin 2) :
    |P.score Y X j| ≤ (2*(C/δ)*(1+C))*(1+r2 X) := by
  have hC0 : 0 ≤ C := by linarith
  have hcoeff : |P.a|+|P.b|+|P.c| ≤ C := by
    have hy := norm_nonneg Y
    linarith [hp.base]
  have hy : ‖Y‖ ≤ C := by
    have ha := abs_nonneg P.a
    have hb := abs_nonneg P.b
    have hc := abs_nonneg P.c
    linarith [hp.base]
  have hprec := Sym.precision_coeff_bound hp.pos hδ hp.det hcoeff
  have h := Sym.score_abs_bound_of_coefficients P Y X (by positivity) hC0 hprec hy j
  exact h

theorem logSpeed_abs_bound_of_parameters {P B : Sym} {Y m V W : Point2}
    {δ C : ℝ} (hδ : 0 < δ) (hC : 1 ≤ C)
    (hp : Parameters δ C P B Y m V W) (X : Point2) :
    |P.logSpeed B Y m X| ≤
    (2*C*(2*(C/δ)*(1+C)) + 2*C*(2*(C/δ)*(1+C))^2 + 2*C^2/δ) *
        (1+r2 X)^2 := by
  let K : ℝ := C/δ
  let S : ℝ := 2*(C/δ)*(1+C)
  let T : ℝ := 2*C*S+2*C*S^2+2*C^2/δ
  have hC0 : 0 ≤ C := by linarith
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hbase : 1 ≤ 1+r2 X := by have hx := r2_nonneg X; linarith
  have hs0 : |P.score Y X 0| ≤ S*(1+r2 X) := by
    simpa only [S] using score_abs_bound_of_parameters hδ hC hp X 0
  have hs1 : |P.score Y X 1| ≤ S*(1+r2 X) := by
    simpa only [S] using score_abs_bound_of_parameters hδ hC hp X 1
  have hnormm : ‖m‖ ≤ C := by
    have ha := abs_nonneg B.a
    have hb := abs_nonneg B.b
    have hc := abs_nonneg B.c
    linarith [hp.speed]
  have hm0 : |m 0| ≤ C := (Sym.coord_abs_le_norm m 0).trans hnormm
  have hm1 : |m 1| ≤ C := (Sym.coord_abs_le_norm m 1).trans hnormm
  have hdot : |dot2 m (P.score Y X)| ≤ 2*C*S*(1+r2 X) := by
    unfold dot2
    rw [Fin.sum_univ_two]
    have h0 : |m 0 * P.score Y X 0| ≤ C*(S*(1+r2 X)) := by
      rw [abs_mul]
      exact (mul_le_mul hm0 hs0 (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have h1 : |m 1 * P.score Y X 1| ≤ C*(S*(1+r2 X)) := by
      rw [abs_mul]
      exact (mul_le_mul hm1 hs1 (abs_nonneg _) (by positivity)).trans_eq (by ring)
    calc
      |m 0 * P.score Y X 0 + m 1 * P.score Y X 1| ≤
          |m 0 * P.score Y X 0|+|m 1 * P.score Y X 1| := abs_add_le _ _
      _ ≤ C*(S*(1+r2 X))+C*(S*(1+r2 X)) := add_le_add h0 h1
      _ = 2*C*S*(1+r2 X) := by ring
  have hBform : |B.form (P.score Y X 0) (P.score Y X 1)| ≤
      4*C*S^2*(1+r2 X)^2 := by
    have hs0' : |P.score Y X 0| ≤ S*(1+r2 X) := hs0
    have hs1' : |P.score Y X 1| ≤ S*(1+r2 X) := hs1
    have hsprod : 0 ≤ S*(1+r2 X) := mul_nonneg hS (by linarith [r2_nonneg X])
    have hcoef : |B.a|+|B.b|+|B.c| ≤ C := by
      have hm := norm_nonneg m
      linarith [hp.speed]
    have hh := abs_form_le B (P.score Y X 0) (P.score Y X 1)
      hC0 hsprod hcoef hs0' hs1'
    calc
      |B.form (P.score Y X 0) (P.score Y X 1)| ≤ 4*C*(S*(1+r2 X))^2 := hh
      _ = 4*C*S^2*(1+r2 X)^2 := by ring
  have htrace : |B.tracePair P.prec| ≤ 4*C*K := by
    have hcoeff : |P.a|+|P.b|+|P.c| ≤ C := by
      have hy := norm_nonneg Y
      linarith [hp.base]
    have hprec := Sym.precision_coeff_bound hp.pos hδ hp.det hcoeff
    have hB : |B.a|+|B.b|+|B.c| ≤ C := by
      have hm := norm_nonneg m
      linarith [hp.speed]
    simpa [K] using abs_tracePair_le B P.prec hC0 hB hprec
  have hterm : |(B.form (P.score Y X 0) (P.score Y X 1)-B.tracePair P.prec)/2| ≤
      2*C*S^2*(1+r2 X)^2 + 2*C*K := by
    have hnum : |B.form (P.score Y X 0) (P.score Y X 1)-B.tracePair P.prec| ≤
        4*C*S^2*(1+r2 X)^2+4*C*K := by
      calc
        |B.form (P.score Y X 0) (P.score Y X 1)-B.tracePair P.prec| ≤
            |B.form (P.score Y X 0) (P.score Y X 1)|+|B.tracePair P.prec| := abs_sub _ _
        _ ≤ 4*C*S^2*(1+r2 X)^2+4*C*K := add_le_add hBform htrace
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    calc
      |B.form (P.score Y X 0) (P.score Y X 1)-B.tracePair P.prec| / 2 ≤
          (4*C*S^2*(1+r2 X)^2+4*C*K)/2 := div_le_div_of_nonneg_right hnum (by norm_num)
      _ = 2*C*S^2*(1+r2 X)^2+2*C*K := by ring
  have htotal : |P.logSpeed B Y m X| ≤
      2*C*S*(1+r2 X)+2*C*S^2*(1+r2 X)^2+2*C*K := by
    have h := abs_add_le (dot2 m (P.score Y X))
      ((B.form (P.score Y X 0) (P.score Y X 1)-B.tracePair P.prec)/2)
    dsimp [Sym.logSpeed]
    exact (by
      calc
        |dot2 m (P.score Y X)+(B.form (P.score Y X 0) (P.score Y X 1)-B.tracePair P.prec)/2| ≤
            |dot2 m (P.score Y X)|+
              |(B.form (P.score Y X 0) (P.score Y X 1)-B.tracePair P.prec)/2| := h
      _ ≤ 2*C*S*(1+r2 X)+(2*C*S^2*(1+r2 X)^2+2*C*K) := add_le_add hdot hterm
      _ = 2*C*S*(1+r2 X)+2*C*S^2*(1+r2 X)^2+2*C*K := by ring)
  have hfinal : 2*C*S*(1+r2 X)+2*C*S^2*(1+r2 X)^2+2*C*K ≤ T*(1+r2 X)^2 := by
    dsimp [T]
    have hpoly : 1 ≤ (1+r2 X)^2 := by nlinarith [hbase]
    have hpoly' : 1+r2 X ≤ (1+r2 X)^2 := by nlinarith [hbase]
    have hKeq : 2*C*K = 2*C^2/δ := by dsimp [K]; ring
    calc
      2*C*S*(1+r2 X)+2*C*S^2*(1+r2 X)^2+2*C*K =
          2*C*S*(1+r2 X)+2*C*S^2*(1+r2 X)^2+2*C^2/δ := by rw [hKeq]
      _ ≤ 2*C*S*(1+r2 X)^2+2*C*S^2*(1+r2 X)^2+(2*C^2/δ)*(1+r2 X)^2 := by
          have h1 := mul_le_mul_of_nonneg_left hpoly' (by positivity : 0 ≤ 2*C*S)
          have h2 := mul_le_mul_of_nonneg_left hpoly (by positivity : 0 ≤ 2*C*S^2)
          have h3 := mul_le_mul_of_nonneg_left hpoly (by positivity : 0 ≤ 2*C^2/δ)
          linarith
      _ = T*(1+r2 X)^2 := by dsimp [T]; ring
  simpa [K,S,T] using htotal.trans hfinal

end Bayes

end Arc

end
end Landau.Sharp
