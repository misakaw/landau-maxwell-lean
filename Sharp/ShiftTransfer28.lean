module
public import Sharp.ShiftSecant28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Shift

open Landau.Dynamics Landau.Velocity.Atom


variable {H G A : ℝ → ℝ} {B ε R u v : ℝ}

/-- An increase on any radius has a witness on a fixed compact interval
of positive radii. The witness length is independent of the function. -/
theorem witness (hB : 0 < B) (hε : 0 < ε) :
    ∃ u R h η : ℝ, 0 < u ∧ u ≤ R ∧ 0 < h ∧ 0 < η ∧
      ∀ H G A : ℝ → ℝ, Control H G A B →
        ∀ r, 0 ≤ r → ε*r < G r → ∃ z ∈ Icc u R, η ≤ H (z+h)-H z := by
  let v := ε/(4*B)
  let l := ε*v/(4*B)
  have hv : 0 < v := by unfold v; positivity
  have hl : 0 < l := by unfold l; positivity
  have hu : 4*B*v ≤ ε := le_of_eq (mul_div_cancel₀ _ (by positivity))
  have hh : 4*B*l ≤ ε*v := le_of_eq (mul_div_cancel₀ _ (by positivity))
  exact ⟨v,_,l,ε*v/4*l,hv,le_max_left _ _,hl,by positivity,
    fun _ _ _ hc _ hr he => hc.detect hB hε hv hu hl hh hr he⟩

variable {ι : Type*} {l : Filter ι} {F D J : ι → ℝ → ℝ}

/-- In particular this converts monotonicity in a limiting model into
a bound uniform down to zero displacement. It needs no mixed derivative
between the approximation parameter and the displacement. -/
theorem uniform (hB : 0 < B) (hc : ∀ᶠ n in l, Control (F n) (D n) (J n) B)
    (hs : ∀ u R h η : ℝ, 0 < u → u ≤ R → 0 < h → 0 < η →
      ∀ᶠ n in l, ∀ z ∈ Icc u R, F n (z+h)-F n z < η)
    (hε : 0 < ε) :
    ∀ᶠ n in l, ∀ r, 0 ≤ r → D n r ≤ ε*r := by
  obtain ⟨u,R,h,η,hu,hr,hh,hη,hd⟩ := witness hB hε
  filter_upwards [hc,hs u R h η hu hr hh hη] with n hc' hs' r h₀
  by_contra! hn
  obtain ⟨z,hz,hk⟩ := hd _ _ _ hc' _ h₀ hn
  exact hk.not_gt (hs' z hz)

/-- With one-sided control of the shift contribution, the second
moment of the transverse labels suffices for averaging. -/
theorem average [Fintype ι] {p z : ι → ℝ} {M : ℝ} (hp : ∀ i, 0 ≤ p i)
    (hz : ∀ i, 0 ≤ z i) (hG : ∀ i, D i (z i) ≤ ε * z i)
    (he : ∑ i, p i * (z i)^2 = M) :
    ∑ i, p i * (z i * D i (z i)) ≤ ε*M := by
  rw [← he,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hG i)
    (hz i)) (hp i)).trans_eq (by ring)

#print axioms uniform
#print axioms average

end Shift

end
end Landau.Sharp
