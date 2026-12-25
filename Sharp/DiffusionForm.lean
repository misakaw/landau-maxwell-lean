module
public import Sharp.Fisher
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open Landau.Angular
open scoped ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {d : ℕ}

/-- Quadratic form of the diagonal part of the diffusion. -/
def diagonalForm (M v : Space d) : ℝ := ∑ i, M i * v i ^ 2

/-- Gram determinant of two vectors. -/
def areaSq (v z : Space d) : ℝ := dot v v * dot z z - dot v z ^ 2

theorem areaSq_eq (v z : Space d) :
    areaSq v z = half (fun i j => (v i * z j - v j * z i)^2) := by
  rw [show areaSq v z = contract (wedge v z) (wedge v z) by
    rw [contract_wedge,dot_comm z v,areaSq,pow_two]]
  exact half_congr fun i j => (pow_two _).symm

theorem areaSq_nonneg (v z : Space d) : 0 ≤ areaSq v z := by
  rw [areaSq_eq,half]
  exact div_nonneg (Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => sq_nonneg _) (by norm_num)

private theorem normal_error (v z : Space d) :
    (∑ i, (dot z z * v i - dot v z * z i)^2) = dot z z * areaSq v z := by
  have he (i : Fin d) : (dot z z * v i - dot v z * z i)^2 =
      dot z z ^ 2 * (v i * v i) - 2 * dot z z * dot v z * (v i * z i) +
        dot v z ^ 2 * (z i * z i) := by ring
  simp only [he,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum]
  unfold areaSq dot
  ring

private theorem positive_form (N v z : Space d) {q b : ℝ}
    (hq : 0 < q) (hb : 0 < b) (hz : 0 < dot z z)
    (hn : ∀ i, 0 ≤ N i) (hN : ∀ i, N i ≤ b) :
    diagonalForm N v * dot z z ≤
      (dot v v + q*b) * (diagonalForm N z + areaSq v z / q) := by
  let Z := dot z z
  let k := dot v z
  let W := areaSq v z
  let C := q*b*Z
  let e := fun i => Z * v i - k * z i
  have hZ : 0 < Z := hz
  have hC : 0 < C := by unfold C; positivity
  have hW : 0 ≤ W := areaSq_nonneg v z
  have ha := Finset.sum_nonneg (s := Finset.univ) fun i _ =>
    mul_nonneg (hn i) (sq_nonneg (z i))
  have he : (∑ i, N i * (e i)^2) ≤ b * (Z * W) := by
    rw [show Z*W = ∑ i, (e i)^2 from (normal_error v z).symm, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hN i) (sq_nonneg _)
  have hs : C * Z^2 * diagonalForm N v ≤
      (k^2+C)*(C * diagonalForm N z + ∑ i, N i * (e i)^2) := by
    simp only [diagonalForm,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have ht := mul_nonneg (hn i) (sq_nonneg (C*z i - k*e i))
    unfold e at ht ⊢
    linarith only [ht]
  have ht := hs.trans (mul_le_mul_of_nonneg_left
    (add_le_add_right he (C*diagonalForm N z)) (by positivity))
  have hp : 0 ≤ diagonalForm N z + W/q :=
    add_nonneg ha (div_nonneg hW hq.le)
  have hi : k^2+C ≤ Z*(dot v v + q*b) := by
    dsimp [W,areaSq,Z] at hW
    dsimp [k,C,Z]
    linarith only [hW]
  have heq : C*diagonalForm N z + b*(Z*W) = C*(diagonalForm N z + W/q) := by
    unfold C
    field_simp
  rw [heq] at ht
  apply le_of_mul_le_mul_left _ (mul_pos hC hZ)
  change C * Z * (diagonalForm N v * Z) ≤ C * Z * ((dot v v + q*b) *
    (diagonalForm N z + W/q))
  linarith only [ht,mul_le_mul_of_nonneg_right hi (mul_nonneg hC.le hp)]

theorem dot_square_nonneg (v : Space d) : 0 ≤ dot v v :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

/-- Pointwise form bound including the case of singular diagonal part.
Here b is an upper bound on the spread of the eigenvalues. -/
theorem diffusion_form (M v z : Space d) {a b q : ℝ} (hq : 0 < q) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hM : ∀ i, a ≤ M i) (hB : ∀ i, M i ≤ a+b) :
    diagonalForm M v * dot z z ≤
      (dot v v + q*b) * (diagonalForm M z + areaSq v z / q) := by
  let N := fun i => M i - a
  have hn (i) : 0 ≤ N i := sub_nonneg.mpr (hM i)
  have hN (i) : N i ≤ b := by unfold N; linarith [hB i]
  have hd (x : Space d) : diagonalForm M x = a * dot x x + diagonalForm N x := by
    simp only [diagonalForm,dot,Finset.mul_sum,← Finset.sum_add_distrib,N]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hv := dot_square_nonneg v
  have hz := dot_square_nonneg z
  have hw := div_nonneg (areaSq_nonneg v z) hq.le
  have hi : diagonalForm N v * dot z z ≤
      (dot v v + q*b) * (diagonalForm N z + areaSq v z / q) := by
    have hc : 0 ≤ (dot v v + q*b) * (diagonalForm N z + areaSq v z / q) :=
      mul_nonneg (by positivity) (add_nonneg (Finset.sum_nonneg fun i _ =>
        mul_nonneg (hn i) (sq_nonneg _)) hw)
    rcases hz.eq_or_lt with hz'|hz'
    · rw [← hz',mul_zero]; exact hc
    rcases hb.eq_or_lt with hb'|hb'
    · have h0 : diagonalForm N v = 0 := Finset.sum_eq_zero fun i _ =>
        by rw [show N i = 0 by linarith [hn i,hN i],zero_mul]
      rwa [h0,zero_mul]
    exact positive_form N v z hq hb' hz' hn hN
  rw [hd v,hd z]
  linarith only [hi,mul_nonneg (mul_nonneg hq.le hb) (mul_nonneg ha hz)]

/-- The actual Maxwell coefficients satisfy the pointwise inequality
at every nonnegative time, without a lower eigenvalue assumption. -/
theorem prescribed_form {μ : Measure (Space d)} (hd : 2 ≤ d) (hm : Standard μ)
    {t : ℝ} (ht : 0 ≤ t) (v z : Space d) :
    diagonalForm (prescribed μ t) v * dot z z ≤
      (dot v v + (d:ℝ)*thermalFactor d t) *
        (diagonalForm (prescribed μ t) z + areaSq v z / order d) := by
  have hq := order_pos hd
  have hr := thermalFactor_pos d t
  have hd' : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  rw [show (d:ℝ)*thermalFactor d t = order d * ((d:ℝ)/order d*thermalFactor d t) by
    field_simp]
  apply diffusion_form _ _ _ hq (sub_nonneg.mpr (thermalFactor_le hd ht))
    (by positivity)
  · intro i
    rw [prescribed]
    linarith only [mul_nonneg hr.le (hm.diffusivity_nonneg hd i)]
  intro i
  have hu : diffusivity μ i ≤ (d:ℝ)/order d :=
    div_le_div_of_nonneg_right (sub_le_self _ (hm.diag_nonneg i)) hq.le
  rw [prescribed]
  linarith only [mul_le_mul_of_nonneg_left hu hr.le]

#print axioms diffusion_form
#print axioms prescribed_form
end
end Landau.Sharp
