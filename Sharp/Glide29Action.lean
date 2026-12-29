module
public import Sharp.Glide29Upper
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Glide
variable {d : ℕ}

open Landau.Velocity.LocalLimit
variable {f g b a p q : Space d → ℝ} {c h t K : ℝ} {k : Fin d}
variable {z : Space d → ℝ} {r s L M C A : ℝ}
variable {F P : ℕ → Space d → ℝ}

variable {V : ℕ → ℝ}

/-- Convergence of the motion paired with a single fixed observable.
The motion norm need only satisfy the indicated quadratic inequality. -/
def Test (F P : ℕ → Space d → ℝ) (V : ℕ → ℝ) (C : ℝ)
    (z : Space d → ℝ) (A : ℝ) : Prop :=
  ∃ (B : ℕ → ℝ) (M : ℝ), Tendsto B atTop (𝓝 A) ∧
    ∀ᶠ n in atTop, AEStronglyMeasurable (loss (F n) (P n) z) ∧
      Bound (quad (F n) z) M ∧
      ∀ r, Bound (loss (F n) (P n) z) r → (V n-B n)^2 ≤ C*r

theorem Strong.action (h : Strong k F P g q c L) (hC : 0 ≤ C)
    (hz : ∀ δ : ℝ, 0 < δ → ∃ z a, Bound (loss g q z) δ ∧
      |a-A| ≤ δ ∧ Test F P V C z a) :
    Tendsto V atTop (𝓝 A) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let t := ε/4
  have ht : 0 < t := by unfold t; positivity
  let r := min t (t^2/(C+1))
  have hr : 0 < r := by unfold r; positivity
  have hl : C*r ≤ t^2 := by
    have hh := (le_div_iff₀ (by positivity : 0 < C+1)).mp (min_le_right t (t^2/(C+1)))
    change r*(C+1) ≤ t^2 at hh
    linarith only [hh,hr]
  obtain ⟨z,a,he,ha,B,M,hb,hh⟩ := hz (r/2) (by positivity)
  have hu := h.upper (M:=M) he (show r/2 < r by linarith only [hr])
    (hh.mono fun _ hx => ⟨hx.1,hx.2.1⟩)
  have hv : |a-A| ≤ t := ha.trans ((half_le_self hr.le).trans (min_le_left _ _))
  filter_upwards [hu,hh,(Metric.tendsto_nhds.mp hb) t ht] with n hn hi hd
  have hw : |V n-B n| ≤ t := by
    apply le_of_sq_le_sq _ ht.le
    rw [sq_abs]
    exact (hi.2.2 _ hn).trans hl
  rw [Real.dist_eq] at hd ⊢
  have hp : ε = 4*t := by unfold t; ring
  linarith only [abs_sub_le (V n) (B n) A,abs_sub_le (B n) a A,hw,hd,hv,ht,hp]

#print axioms Strong.action

end Glide
end
end Landau.Sharp
