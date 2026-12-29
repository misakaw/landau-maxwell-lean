module
public import Sharp.AngleMix28Posterior
public import Sharp.AngleMix28PathDerivative
public import Sharp.TiltMixed28Discrete
public import Landau.GaussTerms
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Flex
variable {d : ℕ}


def dotD (u v : Space d) : ℝ := ∑ j, u j * v j

def gradD (f : Space d → ℝ) (x : Space d) : Space d := fun j => D j f x

def HasGaussianEnvelopeD (f : Space d → ℝ) : Prop :=
  ∃ a C : ℝ, 0 < a ∧ 0 ≤ C ∧ ∀ x, ‖f x‖ ≤ C * Real.exp (-a*r2 x)

def HasPolynomialGrowthD (f : Space d → ℝ) (k : ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖f x‖ ≤ C * (1+r2 x)^k

theorem HasPolynomialGrowthD.neg {f : Space d → ℝ} {k : ℕ}
    (hf : HasPolynomialGrowthD f k) : HasPolynomialGrowthD (fun x => -f x) k := by
  rcases hf with ⟨C,hC,hf⟩
  refine ⟨C,hC,fun x => ?_⟩
  simpa only [norm_neg] using hf x

theorem HasPolynomialGrowthD.const_mul {f : Space d → ℝ} {k : ℕ}
    (hf : HasPolynomialGrowthD f k) (c : ℝ) :
    HasPolynomialGrowthD (fun x => c*f x) k := by
  rcases hf with ⟨C,hC,hf⟩
  refine ⟨|c| * C,mul_nonneg (abs_nonneg _) hC,fun x => ?_⟩
  rw [norm_mul,Real.norm_eq_abs]
  calc
    abs c * ‖f x‖ ≤ abs c * (C*(1+r2 x)^k) :=
      mul_le_mul_of_nonneg_left (hf x) (abs_nonneg _)
    _ = (abs c*C)*(1+r2 x)^k := by ring

theorem HasPolynomialGrowthD.add {f g : Space d → ℝ} {k : ℕ}
    (hf : HasPolynomialGrowthD f k) (hg : HasPolynomialGrowthD g k) :
    HasPolynomialGrowthD (fun x => f x+g x) k := by
  rcases hf with ⟨C,hC,hf⟩
  rcases hg with ⟨E,hE,hg⟩
  refine ⟨C+E,add_nonneg hC hE,fun x => ?_⟩
  calc
    ‖f x+g x‖ ≤ ‖f x‖+‖g x‖ := norm_add_le _ _
    _ ≤ C*(1+r2 x)^k+E*(1+r2 x)^k := add_le_add (hf x) (hg x)
    _ = (C+E)*(1+r2 x)^k := by ring

theorem HasPolynomialGrowthD.mul {f g : Space d → ℝ} {k l : ℕ}
    (hf : HasPolynomialGrowthD f k) (hg : HasPolynomialGrowthD g l) :
    HasPolynomialGrowthD (fun x => f x*g x) (k+l) := by
  rcases hf with ⟨C,hC,hf⟩
  rcases hg with ⟨E,hE,hg⟩
  refine ⟨C*E,mul_nonneg hC hE,fun x => ?_⟩
  have hb : 0 ≤ 1+r2 x := by have hx := r2_nonneg x; linarith
  calc
    ‖f x*g x‖ = ‖f x‖*‖g x‖ := norm_mul _ _
    _ ≤ (C*(1+r2 x)^k)*(E*(1+r2 x)^l) :=
      mul_le_mul (hf x) (hg x) (norm_nonneg _) (mul_nonneg hC (pow_nonneg hb _))
    _ = (C*E)*(1+r2 x)^(k+l) := by rw [pow_add]; ring

theorem HasPolynomialGrowthD.sum {ι : Type*} [Fintype ι]
    (f : ι → Space d → ℝ) (k : ℕ)
    (hf : ∀ i, HasPolynomialGrowthD (f i) k) :
    HasPolynomialGrowthD (fun x => ∑ i, f i x) k := by
  classical
  let C : ι → ℝ := fun i => Classical.choose (hf i)
  have hC : ∀ i, 0 ≤ C i := fun i => (Classical.choose_spec (hf i)).1
  have hbound : ∀ i x, ‖f i x‖ ≤ C i*(1+r2 x)^k := fun i x => (Classical.choose_spec (hf i)).2 x
  refine ⟨∑ i,C i,Finset.sum_nonneg fun i _ => hC i,fun x => ?_⟩
  calc
    ‖∑ i,f i x‖ ≤ ∑ i,‖f i x‖ := norm_sum_le _ _
    _ ≤ ∑ i,C i*(1+r2 x)^k := Finset.sum_le_sum fun i _ => hbound i x
    _ = (∑ i,C i)*(1+r2 x)^k := by rw [Finset.sum_mul]

theorem HasPolynomialGrowthD.constant (c : ℝ) (k : ℕ) :
    HasPolynomialGrowthD (fun _ : Space d => c) k := by
  refine ⟨|c|,abs_nonneg _,fun x => ?_⟩
  rw [Real.norm_eq_abs]
  have hb : 1 ≤ 1+r2 x := by have hx := r2_nonneg x; linarith
  exact le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ hb)

theorem HasPolynomialGrowthD.dot {u : Space d} {f : Space d → Space d} {k : ℕ}
    (hf : ∀ j, HasPolynomialGrowthD (fun x => f x j) k) :
    HasPolynomialGrowthD (fun x => dotD u (f x)) k := by
  simpa only [dotD] using HasPolynomialGrowthD.sum
    (fun j x => u j*f x j) k (fun j => (hf j).const_mul (u j))

theorem integrable_of_polynomial_gaussian_boundD
    (f : Space d → ℝ) (k : ℕ) (a C : ℝ)
    (ha : 0 < a) (hC : 0 ≤ C) (hf : AEStronglyMeasurable f volume)
    (hbound : ∀ x, ‖f x‖ ≤ C*(1+r2 x)^k*Real.exp (-a*r2 x)) :
    Integrable f volume := by
  let δ : ℝ := min 1 (a/(2*((k:ℝ)+1)))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδone : δ ≤ 1 := min_le_left _ _
  have hδa : δ ≤ a/(2*((k:ℝ)+1)) := min_le_right _ _
  have hδinv : 1 ≤ δ⁻¹ := by
    by_contra hnot
    have hlt : δ⁻¹ < 1 := lt_of_not_ge hnot
    have hm := mul_lt_mul_of_pos_right hlt hδ
    rw [inv_mul_cancel₀ hδ.ne'] at hm
    nlinarith
  have hkδ : (k:ℝ)*δ ≤ a/2 := by
    have hk : (k:ℝ) ≤ (k:ℝ)+1 := by norm_num
    have htmp : (k:ℝ)*(a/(2*((k:ℝ)+1))) ≤ a/2 := by
      rw [div_eq_mul_inv,div_eq_mul_inv]
      field_simp
      nlinarith [ha,hk]
    exact (mul_le_mul_of_nonneg_left hδa (by positivity)).trans htmp
  have hpoly (x : Space d) : (1+r2 x)^k ≤ (δ⁻¹)^k*Real.exp (((k:ℝ)*δ)*r2 x) := by
    have hbase : 1+r2 x ≤ δ⁻¹*Real.exp (δ*r2 x) := by
      have he := Real.add_one_le_exp (δ*r2 x)
      have hmul := mul_le_mul_of_nonneg_left he (inv_nonneg.mpr hδ.le)
      calc
        1+r2 x ≤ δ⁻¹+r2 x := by nlinarith [hδinv,r2_nonneg x]
        _ = δ⁻¹*(δ*r2 x)+δ⁻¹*1 := by field_simp [hδ.ne']; ring
        _ ≤ δ⁻¹*Real.exp (δ*r2 x) := by simpa [mul_add] using hmul
    have hb : 0 ≤ 1+r2 x := by have hx := r2_nonneg x; linarith
    have hp := pow_le_pow_left₀ hb hbase k
    calc
      (1+r2 x)^k ≤ (δ⁻¹*Real.exp (δ*r2 x))^k := hp
      _ = (δ⁻¹)^k*Real.exp (((k:ℝ)*δ)*r2 x) := by rw [mul_pow,← Real.exp_natCast_mul]; congr 1; ring
  have hpoint (x : Space d) : ‖f x‖ ≤ (C*(δ⁻¹)^k)*Real.exp (-(a/2)*r2 x) := by
    have htail : Real.exp (((k:ℝ)*δ)*r2 x)*Real.exp (-a*r2 x) ≤ Real.exp (-(a/2)*r2 x) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith [hkδ,r2_nonneg x]
    calc
      ‖f x‖ ≤ C*(1+r2 x)^k*Real.exp (-a*r2 x) := hbound x
      _ ≤ C*((δ⁻¹)^k*Real.exp (((k:ℝ)*δ)*r2 x))*Real.exp (-a*r2 x) := by gcongr; exact hpoly x
      _ = (C*(δ⁻¹)^k)*(Real.exp (((k:ℝ)*δ)*r2 x)*Real.exp (-a*r2 x)) := by ring
      _ ≤ (C*(δ⁻¹)^k)*Real.exp (-(a/2)*r2 x) := mul_le_mul_of_nonneg_left htail (by positivity)
  have hrad : Integrable (fun x : Space d => Real.exp (-(a/2)*r2 x)) volume :=
    integrable_radial_exp d (by positivity)
  exact (hrad.const_mul (C*(δ⁻¹)^k)).mono' hf (ae_of_all _ hpoint)

theorem HasGaussianEnvelopeD.integrable {f : Space d → ℝ}
    (h : HasGaussianEnvelopeD f) (hf : AEStronglyMeasurable f volume) : Integrable f volume := by
  rcases h with ⟨a,C,ha,hC,hbound⟩
  have hb : ∀ x, ‖f x‖ ≤ C*(1+r2 x)^0*Real.exp (-a*r2 x) := by intro x; simpa using hbound x
  exact integrable_of_polynomial_gaussian_boundD f 0 a C ha hC hf hb

theorem posterior_hasPolynomialGrowthD {n : ℕ} (w : Fin n → ℝ)
    (R : Fin n → Space d → ℝ) (f : Fin n → Space d → ℝ) (k : ℕ)
    (hpos : ∀ x, TiltMixed.Positive w R x)
    (hf : ∀ i, HasPolynomialGrowthD (f i) k) :
    HasPolynomialGrowthD (AngleMix.posterior w R f) k := by
  classical
  let C : Fin n → ℝ := fun i => Classical.choose (hf i)
  have hC : ∀ i, 0 ≤ C i := fun i => (Classical.choose_spec (hf i)).1
  have hbound : ∀ i x, ‖f i x‖ ≤ C i*(1+r2 x)^k := fun i x => (Classical.choose_spec (hf i)).2 x
  refine ⟨∑ i,C i,Finset.sum_nonneg fun i _ => hC i,fun x => ?_⟩
  let Ctot := ∑ i,C i
  have hCi (i : Fin n) : C i ≤ Ctot := by
    dsimp [Ctot]
    exact Finset.single_le_sum (fun j _ => hC j) (Finset.mem_univ i)
  have hbase : 0 ≤ 1+r2 x := by have hx := r2_nonneg x; linarith
  have hpoly : 0 ≤ (1+r2 x)^k := pow_nonneg hbase _
  rw [AngleMix.posterior_eq_sum_weights]
  have hweight (i : Fin n) : 0 ≤ AngleMix.posteriorWeight w R i x := (hpos x).weights i
  calc
    ‖∑ i,AngleMix.posteriorWeight w R i x*f i x‖ ≤
        ∑ i,‖AngleMix.posteriorWeight w R i x*f i x‖ := norm_sum_le _ _
    _ ≤ ∑ i,AngleMix.posteriorWeight w R i x*(Ctot*(1+r2 x)^k) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (hweight i)]
      exact mul_le_mul_of_nonneg_left
        ((hbound i x).trans (mul_le_mul_of_nonneg_right (hCi i) hpoly)) (hweight i)
    _ = (∑ i,AngleMix.posteriorWeight w R i x)*(Ctot*(1+r2 x)^k) := by rw [← Finset.sum_mul]
    _ = Ctot*(1+r2 x)^k := by rw [AngleMix.posteriorWeight_sum w R x (hpos x).pos.ne']; ring

theorem integrable_product_of_envelope_growthD {f g : Space d → ℝ} {k : ℕ}
    (hf : HasGaussianEnvelopeD f) (hg : HasPolynomialGrowthD g k)
    (hm : AEStronglyMeasurable (fun x => f x*g x) volume) : Integrable (fun x => f x*g x) volume := by
  rcases hf with ⟨a,A,ha,hA,hf⟩
  rcases hg with ⟨C,hC,hg⟩
  have hb : ∀ x, ‖f x*g x‖ ≤ (A*C)*(1+r2 x)^k*Real.exp (-a*r2 x) := by
    intro x
    calc
      ‖f x*g x‖ = ‖f x‖*‖g x‖ := norm_mul _ _
      _ ≤ (A*Real.exp (-a*r2 x))*(C*(1+r2 x)^k) :=
        mul_le_mul (hf x) (hg x) (norm_nonneg _) (mul_nonneg hA (Real.exp_nonneg _))
      _ = (A*C)*(1+r2 x)^k*Real.exp (-a*r2 x) := by ring
  exact integrable_of_polynomial_gaussian_boundD _ k a (A*C) ha (mul_nonneg hA hC) hm hb

theorem integrable_numerator_of_envelopesD {n : ℕ} {w : Fin n → ℝ}
    {R f : Fin n → Space d → ℝ} {k : ℕ}
    (hR : ∀ i, HasGaussianEnvelopeD (R i))
    (hf : ∀ i, HasPolynomialGrowthD (f i) k)
    (hm : ∀ i, AEStronglyMeasurable (fun x => R i x*f i x) volume) :
    Integrable (fun x => AngleMix.numerator w R f x) volume := by
  have hterm : ∀ i, Integrable (fun x => R i x*f i x) volume :=
    fun i => integrable_product_of_envelope_growthD (hR i) (hf i) (hm i)
  have hsum : Integrable (fun x => ∑ i,w i*(R i x*f i x)) volume :=
    integrable_finsetSum _ (fun i _ => (hterm i).const_mul (w i))
  have heq : (fun x => AngleMix.numerator w R f x) =
      fun x => ∑ i,w i*(R i x*f i x) := by
    funext x
    unfold AngleMix.numerator
    congr 1
    funext i
    ring
  rw [heq]
  exact hsum

end Flex

end
end Landau.Sharp
