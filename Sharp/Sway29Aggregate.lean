module
public import Sharp.Sway29Track
public import Sharp.Sway29Travel
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped Matrix ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Sway
open Flex AngleMix
variable {d : ℕ}
variable {n : ℕ} {w : Fin n → ℝ}

variable {ι : Type*} [Fintype ι] {p L : ι → ℝ} {R : ι → Track n d}
variable {j : Fin d} {M : Space d} {A B c I v s t x : ℝ}

def average (p : ι → ℝ) (R : ι → Track n d) (j : Fin d) (x : ℝ) : ℝ :=
  ∑ i, p i * (R i).value j x

def changeRate (p : ι → ℝ) (R : ι → Track n d) (j : Fin d) (x : ℝ) : ℝ :=
  ∑ i, p i * (R i).slope j x

theorem derivative (h : ∀ i, (R i).BoundedAt j M c (L i) x) :
    HasDerivAt (average p R j)
      (changeRate p R j x-M j * average p R j x) x := by
  have hn := HasDerivAt.fun_sum (u:=Finset.univ)
    (fun i _ => (h i).deriv.const_mul (p i))
  apply hn.congr_deriv
  unfold average changeRate
  simp only [Finset.mul_sum,mul_sub,Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl (fun i _ => ?_)
  ring

theorem average_bound (hp : ∀ i, 0 ≤ p i) (hl : ∀ i, 0 ≤ L i)
    (hc : 0 < c) (h : ∀ i, (R i).BoundedAt j M c (L i) x)
    (hI : ∑ i, p i * (R i).rate x ≤ I) (hv : ∑ i, p i * L i ≤ v) :
    (changeRate p R j x)^2 ≤ I*(2*c*v) := by
  have hb (i) := (h i).estimates hc (hl i)
  have hn (i) : 0 ≤ 2*c*L i := mul_nonneg (by positivity) (hl i)
  have ha (i) := (hb i).1
  have hi := (Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (ha i)).trans hI
  apply (square_sum hp ha hn (fun i => (hb i).2)).trans
  refine mul_le_mul hI ?_ (Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (hn i)) hi
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hv (by positivity))
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => le_of_eq (by ring)

/-- Control between positive parameters. The motion moment requirements
hold at each label, while the Fisher cost is averaged before taking a root. -/
theorem integrate (hp : ∀ i, 0 ≤ p i) (hl : ∀ i, 0 ≤ L i)
    (hc : 0 < c) (hst : s ≤ t) (hm : 0 ≤ M j) (ha : 0 ≤ A)
    (h₀ : average p R j s ≤ A)
    (h : ∀ x ∈ Icc s t, ∀ i, (R i).BoundedAt j M c (L i) x)
    (hI : ∀ x ∈ Icc s t, ∑ i, p i * (R i).rate x ≤ I) (hv : ∑ i, p i * L i ≤ v) :
    average p R j t ≤ A + Real.sqrt (I*(2*c*v))*(t-s) := by
  refine travel (G:=changeRate p R j) hst hm ha (Real.sqrt_nonneg _) h₀
    (fun x hx => derivative (h x hx)) (fun x hx => ?_)
  exact Real.le_sqrt_of_sq_le (average_bound hp hl hc (h x hx) (hI x hx) hv)

/-- A second path, with no frame velocity and no mean velocity, can
change the conditional covariances even when the action starts negative. -/
theorem difference (hp : ∀ i, 0 ≤ p i) (hl : ∀ i, 0 ≤ L i)
    (hc : 0 < c) (hst : s ≤ t) (hm : M j = 0)
    (h : ∀ x ∈ Icc s t, ∀ i, (R i).BoundedAt j M c (L i) x)
    (hI : ∀ x ∈ Icc s t, ∑ i, p i * (R i).rate x ≤ I) (hv : ∑ i, p i * L i ≤ v) :
    average p R j t ≤ average p R j s + Real.sqrt (I*(2*c*v))*(t-s) := by
  let F x := average p R j x-average p R j s
  have hh (x) (hx : x ∈ Icc s t) :
      HasDerivAt F (changeRate p R j x-0*F x) x := by
    have hd := (derivative (p:=p) (h x hx)).sub_const (average p R j s)
    simpa only [F,hm,zero_mul] using hd
  have ht := travel (G:=changeRate p R j) hst le_rfl (le_refl (0:ℝ))
    (Real.sqrt_nonneg (I*(2*c*v))) (show F s ≤ 0 by simp [F]) hh
    (fun x hx => Real.le_sqrt_of_sq_le (average_bound hp hl hc (h x hx) (hI x hx) hv))
  unfold F at ht
  linarith only [ht]

#print axioms integrate
#print axioms difference

end Sway
end
end Landau.Sharp
