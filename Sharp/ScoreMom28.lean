module
public import Sharp.AngleMix28Gaussian
public import Sharp.TiltMixed28Expected
public import Sharp.Arc28Quadratic
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace ScoreMom28
open AngleMix

variable {d : ℕ} (i j k l : Fin d)

abbrev Plane := Point2

/-- Covariance matrix of the conditional Gaussian score. For `Σ=L Lᵀ`,
this is `Σ⁻¹`, written directly in the whitened coordinates. -/
def scoreCovariance (L : Plane ≃L[ℝ] Plane) : Arc.Sym :=
  ⟨dot2 (L.symm (e (0 : Fin 2))) (L.symm (e (0 : Fin 2))),
   dot2 (L.symm (e (0 : Fin 2))) (L.symm (e (1 : Fin 2))),
   dot2 (L.symm (e (1 : Fin 2))) (L.symm (e (1 : Fin 2)))⟩

/-- The centered affine Gaussian score polynomial associated with a mean
velocity `m` and covariance derivative `B`. Here `B` is `Σ′`, without an
extra scale factor. -/
def scoreQuadratic (L : Plane ≃L[ℝ] Plane) (Y m : Plane) (B : Arc.Sym)
    (x : Plane) : ℝ :=
  dot2 m (AngleMix.affineGaussianScore L Y x) +
    (B.form (AngleMix.affineGaussianScore L Y x 0)
      (AngleMix.affineGaussianScore L Y x 1) -
      B.tracePair (scoreCovariance L)) / 2

def covarianceOfLinearScores (u v : Point2) : Arc.Sym :=
  ⟨dot2 u u, dot2 u v, dot2 v v⟩

def scoreQuadraticVariance (H B : Arc.Sym) : ℝ :=
  (H.tracePair B)^2 / 2 - H.det * B.det

def standardQuadraticScore (u v m : Point2) (B : Arc.Sym) (z : Point2) : ℝ :=
  m 0 * dot2 u z + m 1 * dot2 v z +
    (B.form (dot2 u z) (dot2 v z) -
      B.tracePair (covarianceOfLinearScores u v)) / 2

/-- Fourth coordinate moments of the actual normalized Gaussian density. -/
theorem mean_gauss_four :
    Mean volume
      ((if i = j then 1 else 0) * (if k = l then 1 else 0) +
       (if i = k then 1 else 0) * (if j = l then 1 else 0) +
       (if i = l then 1 else 0) * (if j = k then 1 else 0))
      (fun x : Space d => x i * x j * x k * x l * gauss (d := d) 1 x) := by
  have hf : GaussTerm (fun x : Space d => x j * x k * x l * gauss (d := d) 1 x) := by
    have h0 := GaussTerm.normal (d := d) (s := (1:ℝ)) (by norm_num)
    have h1 := ((h0.coord j).coord k).coord l
    convert h1 using 1
    funext x
    ring
  have hquart : Integrable
      (fun x : Space d => x i * x j * x k * x l * gauss (d := d) 1 x) := by
    have hi := (hf.coord i).integrable
    exact hi.congr (ae_of_all _ fun x => by ring)
  let f : Space d → ℝ := fun x => x j * x k * x l * gauss (d := d) 1 x
  have hf' : GaussTerm f := by
    simpa only [f] using hf
  have hD := hf'.mean_D i
  have hEq : (fun x : Space d => D i f x) = fun x =>
      ((if i = j then 1 else 0 : ℝ) * x k * x l +
       (if i = k then 1 else 0 : ℝ) * x j * x l +
       (if i = l then 1 else 0 : ℝ) * x j * x k -
       x i * x j * x k * x l) * gauss (d := d) 1 x := by
    funext x
    dsimp [f]
    have htriple : ContDiff ℝ ∞ (fun x : Space d => x j * x k * x l) := by fun_prop
    rw [D_mul i x htriple (smooth_gauss 1)]
    rw [D_mul i x (by fun_prop) (by fun_prop)]
    rw [D_mul i x (by fun_prop) (by fun_prop)]
    rw [D_coord, D_coord, D_coord, D_gauss]
    ring
  have h2kl := mean_gauss_pair (d := d) k l (by norm_num : (0:ℝ)<1)
  have h2jl := mean_gauss_pair (d := d) j l (by norm_num : (0:ℝ)<1)
  have h2jk := mean_gauss_pair (d := d) j k (by norm_num : (0:ℝ)<1)
  have hq : Mean volume (∫ x, x i * x j * x k * x l * gauss (d := d) 1 x)
      (fun x : Space d => x i * x j * x k * x l * gauss (d := d) 1 x) :=
    ⟨hquart, rfl⟩
  have hsum := ((h2kl.scale (if i = j then 1 else 0)).add
    (h2jl.scale (if i = k then 1 else 0))).add
    ((h2jk.scale (if i = l then 1 else 0)).sub hq)
  have hsumEq : (fun x : Space d =>
      (if i = j then 1 else 0 : ℝ) * (x k * x l * gauss 1 x) +
      (if i = k then 1 else 0 : ℝ) * (x j * x l * gauss 1 x) +
      (if i = l then 1 else 0 : ℝ) * (x j * x k * gauss 1 x) -
      x i * x j * x k * x l * gauss 1 x) =
      (fun x => ((if i = j then 1 else 0 : ℝ) * x k * x l +
       (if i = k then 1 else 0 : ℝ) * x j * x l +
       (if i = l then 1 else 0 : ℝ) * x j * x k -
       x i * x j * x k * x l) * gauss 1 x) := by
    funext x
    ring
  have hzero : ∫ x : Space d,
      ((if i = j then 1 else 0 : ℝ) * x k * x l +
       (if i = k then 1 else 0 : ℝ) * x j * x l +
       (if i = l then 1 else 0 : ℝ) * x j * x k -
       x i * x j * x k * x l) * gauss (d := d) 1 x = 0 := by
    calc
      _ = ∫ x, D i f x := by
        apply integral_congr_ae
        filter_upwards [] with x
        exact (congrFun hEq x).symm
      _ = 0 := hD.value
  have hzero' : ∫ x : Space d,
      (if i = j then 1 else 0 : ℝ) * (x k * x l * gauss 1 x) +
      (if i = k then 1 else 0 : ℝ) * (x j * x l * gauss 1 x) +
      ((if i = l then 1 else 0 : ℝ) * (x j * x k * gauss 1 x) -
       x i * x j * x k * x l * gauss 1 x) = 0 := by
    calc
      _ = ∫ x : Space d,
          ((if i = j then 1 else 0 : ℝ) * x k * x l +
           (if i = k then 1 else 0 : ℝ) * x j * x l +
           (if i = l then 1 else 0 : ℝ) * x j * x k -
           x i * x j * x k * x l) * gauss 1 x := by
        apply integral_congr_ae
        filter_upwards [] with x
        calc
          _ = (if i = j then 1 else 0 : ℝ) * x k * x l * gauss 1 x +
              (if i = k then 1 else 0 : ℝ) * x j * x l * gauss 1 x +
              (if i = l then 1 else 0 : ℝ) * x j * x k * gauss 1 x -
              x i * x j * x k * x l * gauss 1 x := by ring
          _ = ((if i = j then 1 else 0 : ℝ) * x k * x l +
              (if i = k then 1 else 0 : ℝ) * x j * x l +
              (if i = l then 1 else 0 : ℝ) * x j * x k -
              x i * x j * x k * x l) * gauss 1 x := by
            calc
              _ = (if i = j then 1 else 0 : ℝ) * (x k * x l * gauss 1 x) +
                  (if i = k then 1 else 0 : ℝ) * (x j * x l * gauss 1 x) +
                  (if i = l then 1 else 0 : ℝ) * (x j * x k * gauss 1 x) -
                  x i * x j * x k * x l * gauss 1 x := by ring
              _ = _ := congrFun hsumEq x
      _ = 0 := hzero
  have hv := hsum.value
  rw [hzero'] at hv
  exact ⟨hquart, by linarith⟩

/-- Every third coordinate moment of the centered Gaussian vanishes. -/
theorem mean_gauss_three :
    Mean volume 0
      (fun x : Space d => x i * x j * x k * gauss (d := d) 1 x) := by
  have hf : GaussTerm (fun x : Space d => x j * x k * gauss (d := d) 1 x) := by
    convert ((GaussTerm.normal (d := d) (s := (1:ℝ)) (by norm_num)).coord j).coord k using 1
    funext x
    ring
  have htriple : Integrable
      (fun x : Space d => x i * x j * x k * gauss (d := d) 1 x) := by
    have hi := (hf.coord i).integrable
    exact hi.congr (ae_of_all _ fun x => by ring)
  let f : Space d → ℝ := fun x => x j * x k * gauss (d := d) 1 x
  have hD := hf.mean_D i
  have hEq : (fun x : Space d => D i f x) = fun x =>
      ((if i = j then 1 else 0 : ℝ) * x k +
       (if i = k then 1 else 0 : ℝ) * x j - x i * x j * x k) *
         gauss (d := d) 1 x := by
    funext x
    dsimp [f]
    rw [D_mul i x (by fun_prop) (smooth_gauss 1),
      D_mul i x (by fun_prop) (by fun_prop), D_coord, D_coord, D_gauss]
    ring
  have hi := mean_gauss_coord (d := d) i (by norm_num : (0:ℝ)<1)
  have hj := mean_gauss_coord (d := d) j (by norm_num : (0:ℝ)<1)
  have hk := mean_gauss_coord (d := d) k (by norm_num : (0:ℝ)<1)
  have hq : Mean volume (∫ x, x i * x j * x k * gauss (d := d) 1 x)
      (fun x : Space d => x i * x j * x k * gauss (d := d) 1 x) := ⟨htriple,rfl⟩
  have hsum := ((hk.scale (if i = j then 1 else 0)).add
    (hj.scale (if i = k then 1 else 0))).sub hq
  have hzero : ∫ x : Space d,
      (if i = j then 1 else 0 : ℝ) * (x k * gauss 1 x) +
      (if i = k then 1 else 0 : ℝ) * (x j * gauss 1 x) -
      x i * x j * x k * gauss 1 x = 0 := by
    calc
      _ = ∫ x, D i f x := by
        apply integral_congr_ae
        filter_upwards [] with x
        calc
          _ = ((if i = j then 1 else 0 : ℝ) * x k +
              (if i = k then 1 else 0 : ℝ) * x j - x i * x j * x k) * gauss 1 x := by ring
          _ = D i f x := (congrFun hEq x).symm
      _ = 0 := hD.value
  have hv := hsum.value
  rw [hzero] at hv
  exact ⟨htriple, by linarith⟩

/-- Second Wick rule for arbitrary linear forms of the two-dimensional standard
Gaussian; the coefficient vectors are not assumed independent or orthogonal. -/
theorem mean_linear_two (u v : Point2) :
    Mean volume (dot2 u v)
      (fun z : Point2 => dot2 u z * dot2 v z * gauss (d := 2) 1 z) := by
  have hsum : Mean volume
      (∑ i : Fin 2, ∑ j : Fin 2,
        u i * v j * (if i = j then 1 else 0))
      (fun z : Point2 => ∑ i : Fin 2, ∑ j : Fin 2,
        u i * v j * (z i * z j * gauss (d := 2) 1 z)) := by
    apply Mean.univ
    intro i
    apply Mean.univ
    intro j
    exact (mean_gauss_pair (d := 2) i j zero_lt_one).scale (u i * v j)
  have hval : (∑ i : Fin 2, ∑ j : Fin 2,
        u i * v j * (if i = j then 1 else 0)) = dot2 u v := by
    simp [dot2, Fin.sum_univ_two]
  have hfun : (fun z : Point2 => ∑ i : Fin 2, ∑ j : Fin 2,
      u i * v j * (z i * z j * gauss (d := 2) 1 z)) =
      fun z => dot2 u z * dot2 v z * gauss (d := 2) 1 z := by
    funext z
    simp [dot2, Fin.sum_univ_two]
    ring
  exact (hsum.change_value hval).congr (fun z => congrFun hfun z)

/-- First centered moment of every linear functional. -/
theorem mean_linear_one (u : Point2) :
    Mean volume 0 (fun z : Point2 => dot2 u z * gauss (d := 2) 1 z) := by
  have hsum : Mean volume (∑ i : Fin 2, u i * 0)
      (fun z : Point2 => ∑ i : Fin 2, u i * (z i * gauss (d := 2) 1 z)) := by
    apply Mean.univ
    intro i
    exact (mean_gauss_coord (d := 2) i zero_lt_one).scale (u i)
  have hval : (∑ i : Fin 2, u i * 0) = 0 := by simp
  have hfun : (fun z : Point2 => ∑ i : Fin 2, u i * (z i * gauss (d := 2) 1 z)) =
      fun z => dot2 u z * gauss (d := 2) 1 z := by
    funext z
    simp [dot2, Fin.sum_univ_two]
    ring
  exact (hsum.change_value hval).congr (fun z => congrFun hfun z)

/-- Third Wick rule for arbitrary two-dimensional linear forms. -/
theorem mean_linear_three (u v w : Point2) :
    Mean volume 0 (fun z : Point2 =>
      dot2 u z * dot2 v z * dot2 w z * gauss (d := 2) 1 z) := by
  have hsum : Mean volume
      (∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2, u i * v j * w k * 0)
      (fun z : Point2 => ∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2,
        u i * v j * w k * (z i * z j * z k * gauss (d := 2) 1 z)) := by
    apply Mean.univ
    intro i
    apply Mean.univ
    intro j
    apply Mean.univ
    intro k
    exact (mean_gauss_three (d := 2) i j k).scale (u i * v j * w k)
  have hval : (∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2, u i * v j * w k * 0) = 0 := by simp
  have hfun : (fun z : Point2 => ∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2,
      u i * v j * w k * (z i * z j * z k * gauss (d := 2) 1 z)) =
      fun z => dot2 u z * dot2 v z * dot2 w z * gauss (d := 2) 1 z := by
    funext z
    simp [dot2, Fin.sum_univ_two]
    ring
  exact (hsum.change_value hval).congr (fun z => congrFun hfun z)

/-- Fourth Wick rule for arbitrary two-dimensional linear forms. -/
theorem mean_linear_four (u v w z : Point2) :
    Mean volume
      (dot2 u v * dot2 w z + dot2 u w * dot2 v z + dot2 u z * dot2 v w)
      (fun y : Point2 => dot2 u y * dot2 v y * dot2 w y * dot2 z y *
        gauss (d := 2) 1 y) := by
  have hsum : Mean volume
      (∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2, ∑ l : Fin 2,
        u i * v j * w k * z l *
          ((if i = j then 1 else 0) * (if k = l then 1 else 0) +
           (if i = k then 1 else 0) * (if j = l then 1 else 0) +
           (if i = l then 1 else 0) * (if j = k then 1 else 0)))
      (fun y : Point2 => ∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2, ∑ l : Fin 2,
        u i * v j * w k * z l *
          (y i * y j * y k * y l * gauss (d := 2) 1 y)) := by
    apply Mean.univ
    intro i
    apply Mean.univ
    intro j
    apply Mean.univ
    intro k
    apply Mean.univ
    intro l
    exact (mean_gauss_four (d := 2) i j k l).scale (u i * v j * w k * z l)
  have hval : (∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2, ∑ l : Fin 2,
        u i * v j * w k * z l *
          ((if i = j then 1 else 0) * (if k = l then 1 else 0) +
           (if i = k then 1 else 0) * (if j = l then 1 else 0) +
           (if i = l then 1 else 0) * (if j = k then 1 else 0))) =
      dot2 u v * dot2 w z + dot2 u w * dot2 v z + dot2 u z * dot2 v w := by
    simp [dot2, Fin.sum_univ_two]
    ring
  have hfun : (fun y : Point2 => ∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2, ∑ l : Fin 2,
      u i * v j * w k * z l * (y i * y j * y k * y l * gauss (d := 2) 1 y)) =
      fun y => dot2 u y * dot2 v y * dot2 w y * dot2 z y * gauss (d := 2) 1 y := by
    funext y
    simp [dot2, Fin.sum_univ_two]
    ring
  exact (hsum.change_value hval).congr (fun y => congrFun hfun y)

/-- Exact square moment for a linear plus centered quadratic polynomial of a
two-dimensional Gaussian score. -/
theorem mean_standardQuadraticScore_sq (u v m : Point2) (B : Arc.Sym) :
    Mean volume
      (Arc.Sym.form (covarianceOfLinearScores u v) (m 0) (m 1) +
       scoreQuadraticVariance (covarianceOfLinearScores u v) B)
      (fun z : Point2 => standardQuadraticScore u v m B z ^ 2 *
        gauss (d := 2) 1 z) := by
  let H := covarianceOfLinearScores u v
  let a := dot2 u u
  let b := dot2 u v
  let c := dot2 v v
  let U : Point2 → ℝ := fun z => dot2 u z
  let V : Point2 → ℝ := fun z => dot2 v z
  let Q : Point2 → ℝ := fun z => B.form (U z) (V z)
  let qbar : ℝ := B.tracePair H
  let A : Point2 → ℝ := fun z => m 0 * U z + m 1 * V z
  have hu := mean_linear_one u
  have hv := mean_linear_one v
  have huu := mean_linear_two u u
  have huv := mean_linear_two u v
  have hvv := mean_linear_two v v
  have huuu := mean_linear_three u u u
  have huuv := mean_linear_three u u v
  have huvv := mean_linear_three u v v
  have hvvv := mean_linear_three v v v
  have huuuu := mean_linear_four u u u u
  have huuuv := mean_linear_four u u u v
  have huuvv := mean_linear_four u u v v
  have huvvu := mean_linear_four u v v u
  have huvvv := mean_linear_four u v v v
  have hvvvv := mean_linear_four v v v v
  have hA : Mean volume 0 (fun z : Point2 => A z * gauss (d := 2) 1 z) := by
    have h := (hu.scale (m 0)).add (hv.scale (m 1))
    exact (h.change_value (by simp)).congr (fun z => by simp [A, U, V]; ring)
  have hA2 : Mean volume (Arc.Sym.form H (m 0) (m 1))
      (fun z : Point2 => A z ^ 2 * gauss (d := 2) 1 z) := by
    have h := ((huu.scale ((m 0)^2)).add (huv.scale (2*m 0*m 1))).add
      (hvv.scale ((m 1)^2))
    have hvv' : (m 0)^2*dot2 u u + (2*m 0*m 1)*dot2 u v +
        (m 1)^2*dot2 v v = Arc.Sym.form H (m 0) (m 1) := by
      simp [H, covarianceOfLinearScores, Arc.Sym.form]
      ring
    exact (h.change_value hvv').congr (fun z => by simp [A, U, V]; ring)
  have hAq0 : Mean volume 0 (fun z : Point2 => A z * Q z * gauss (d := 2) 1 z) := by
    have h := (((((huuu.scale (m 0*B.a)).add (huuv.scale (m 0*2*B.b))).add
      (huvv.scale (m 0*B.c))).add (huuv.scale (m 1*B.a))).add
      (huvv.scale (m 1*2*B.b))).add (hvvv.scale (m 1*B.c))
    exact (h.change_value (by simp)).congr
      (fun z => by simp [A, Q, U, V, Arc.Sym.form]; ring)
  have hAcenter : Mean volume 0
      (fun z : Point2 => A z * (Q z-qbar) * gauss (d := 2) 1 z) := by
    have h := hAq0.sub (hA.scale qbar)
    exact (h.change_value (by simp)).congr (fun z => by simp [A]; ring)
  have hQ : Mean volume qbar
      (fun z : Point2 => Q z * gauss (d := 2) 1 z) := by
    have h := ((huu.scale B.a).add (huv.scale (2*B.b))).add (hvv.scale B.c)
    have hv' : B.a*dot2 u u + (2*B.b)*dot2 u v + B.c*dot2 v v = qbar := by
      simp [qbar, H, covarianceOfLinearScores, Arc.Sym.tracePair]
    exact (h.change_value hv').congr (fun z => by simp [Q, U, V, Arc.Sym.form]; ring)
  have hQ2 : Mean volume
      (B.a^2*(3*a^2) + (2*B.b)^2*(a*c+2*b^2) + B.c^2*(3*c^2) +
        (2*B.a*2*B.b)*(3*a*b) + (2*B.a*B.c)*(a*c+2*b^2) +
        (2*2*B.b*B.c)*(3*b*c))
      (fun z : Point2 => Q z ^ 2 * gauss (d := 2) 1 z) := by
    have hvalUUUU : dot2 u u * dot2 u u + dot2 u u * dot2 u u +
        dot2 u u * dot2 u u = 3*a^2 := by simp [a]; ring
    have hvalUUUV : dot2 u u * dot2 u v + dot2 u u * dot2 u v +
        dot2 u v * dot2 u u = 3*a*b := by simp [a,b]; ring
    have hvalUUVV : dot2 u u * dot2 v v + dot2 u v * dot2 u v +
        dot2 u v * dot2 u v = a*c+2*b^2 := by simp [a,b,c]; ring
    have hvalUVVV : dot2 u v * dot2 v v + dot2 u v * dot2 v v +
        dot2 u v * dot2 v v = 3*b*c := by simp [b,c]; ring
    have hvalVVVV : dot2 v v * dot2 v v + dot2 v v * dot2 v v +
        dot2 v v * dot2 v v = 3*c^2 := by simp [c]; ring
    have h := (((((huuuu.scale (B.a^2)).add (huuvv.scale ((2*B.b)^2))).add
      (hvvvv.scale (B.c^2))).add (huuuv.scale (2*B.a*2*B.b))).add
      (huuvv.scale (2*B.a*B.c))).add (huvvv.scale (2*2*B.b*B.c))
    have h' := h.change_value (by
      rw [hvalUUUU, hvalUUVV, hvalVVVV, hvalUUUV, hvalUVVV])
    exact h'.congr (fun z => by
      unfold Q U V
      simp only [Arc.Sym.form]
      ring)
  have hQcenter2 : Mean volume (4*scoreQuadraticVariance H B)
      (fun z : Point2 => (Q z-qbar)^2 * gauss (d := 2) 1 z) := by
    have hconst := (mean_gauss 2 zero_lt_one).scale (qbar^2)
    have h := (hQ2.sub (hQ.scale (2*qbar))).add hconst
    have hval : (B.a^2*(3*a^2) + (2*B.b)^2*(a*c+2*b^2) + B.c^2*(3*c^2) +
        (2*B.a*2*B.b)*(3*a*b) + (2*B.a*B.c)*(a*c+2*b^2) +
        (2*2*B.b*B.c)*(3*b*c)) - 2*qbar*qbar + qbar^2*1 =
      4*scoreQuadraticVariance H B := by
      dsimp [qbar, H, a, b, c, covarianceOfLinearScores,
        scoreQuadraticVariance, Arc.Sym.tracePair, Arc.Sym.det]
      ring
    exact (h.change_value hval).congr (fun z => by unfold Q; ring)
  have hfinal := (hA2.add hAcenter).add (hQcenter2.scale (1/4))
  have hvalue : Arc.Sym.form H (m 0) (m 1) + 0 + (1/4)*(4*scoreQuadraticVariance H B) =
      Arc.Sym.form H (m 0) (m 1) + scoreQuadraticVariance H B := by ring
  refine (hfinal.change_value hvalue).congr (fun z => ?_)
  simp [standardQuadraticScore, A, Q, qbar, U, V, H, covarianceOfLinearScores,
    Arc.Sym.form, Arc.Sym.tracePair]
  ring

end ScoreMom28
end
end Landau.Sharp
