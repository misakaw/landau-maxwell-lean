module
public import Sharp.Sway29Aggregate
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

variable {ι : Type*} [Fintype ι] {p L : ι → ℝ}
variable {m : ℕ} {R : ι → Track n d} {S : ι → Track m d}
variable {j : Fin d} {M : Space d} {B c C f I J v s y : ℝ}

/-- A time comparison followed by an affine covariance comparison.
The intermediate output can differ by a change of coordinates. -/
theorem route (hp : ∀ i, 0 ≤ p i) (hl : ∀ i, 0 ≤ L i)
    (hf : 0 < f) (hc : 0 < c) (hC : 0 < C)
    (hs : s ∈ Icc 0 y) (hm : 0 ≤ M j) (hb : 0 ≤ B)
    (h₀ : f * average p R j s ≤ B)
    (h₁ : average p S j 0 = f * average p R j y)
    (hr : ∀ x ∈ Icc s y, ∀ i, (R i).BoundedAt j M c (L i) x)
    (hq : ∀ x ∈ Icc 0 1, ∀ i, (S i).BoundedAt j 0 C (L i) x)
    (hI : ∀ x ∈ Icc s y, ∑ i, p i * (R i).rate x ≤ I)
    (hJ : ∀ x ∈ Icc 0 1, ∑ i, p i * (S i).rate x ≤ J)
    (hv : ∑ i, p i * L i ≤ v) :
    average p S j 1 ≤ f * y * Real.sqrt (I*(2*c*v)) + B + Real.sqrt (J*(2*C*v)) := by
  have ha : average p R j s ≤ B/f := (le_div_iff₀ hf).mpr (by rw [mul_comm]; exact h₀)
  have ht := integrate hp hl hc hs.2 hm (div_nonneg hb hf.le) ha hr hI hv
  have hu := difference hp hl hC zero_le_one (show (0 : Space d) j = 0 from rfl) hq hJ hv
  have hk := mul_le_mul_of_nonneg_left ht hf.le
  rw [mul_add,mul_div_cancel₀ _ hf.ne'] at hk
  rw [h₁,sub_zero,mul_one] at hu
  linarith only [hu,hk,mul_nonneg (mul_nonneg hf.le hs.1) (Real.sqrt_nonneg (I*(2*c*v)))]

/-- Pass to the limit with the frame precision, average Fisher costs,
and score estimate allowed to depend on the approximating index. -/
theorem route_limit {α : Type*} {l : Filter α} [l.NeBot]
    {a b i k e q u : α → ℝ} {P : ℝ}
    (ha : Tendsto a l (𝓝 P)) (hb : Tendsto b l (𝓝 B))
    (hi : Tendsto i l (𝓝 I)) (hk : Tendsto k l (𝓝 J))
    (he : Tendsto e l (𝓝 c)) (hq : Tendsto q l (𝓝 C)) (hu : Tendsto u l (𝓝 v))
    (h : ∀ᶠ z in l, a z ≤ f*y*Real.sqrt (i z*(2*e z*u z)) +
        b z + Real.sqrt (k z*(2*q z*u z))) :
    P ≤ f*y*Real.sqrt (I*(2*c*v)) + B + Real.sqrt (J*(2*C*v)) := by
  have h₁ := (hi.mul ((he.const_mul 2).mul hu)).sqrt
  have h₂ := (hk.mul ((hq.const_mul 2).mul hu)).sqrt
  exact le_of_tendsto_of_tendsto ha (((h₁.const_mul (f*y)).add hb).add h₂) h

#print axioms route
#print axioms route_limit

end Sway
end
end Landau.Sharp
