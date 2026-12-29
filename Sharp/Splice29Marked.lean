module
public import Sharp.Splice29Leaf
@[expose] public section
namespace Landau.Sharp
open Set Filter Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Splice

open Sill (State Data Coord view step drive drift gap slope diag edge gust wind)
open LatticeFlow (Bounded Coeff Motion Expansion Generates)
open scoped BigOperators
variable {q : ℕ}
variable {w z : Word} {d : Data} {x : State q} {a r : ℝ}
def marked (d : Data) (x : State q) (z : Fin q) : Data :=
  {d with H := d.H-d.L*((q:ℝ)*x.C z z)+d.L*Sill.tr x.C
          H₁ := d.H₁-d.L₁*((q:ℝ)*x.C z z)-d.L*((q:ℝ)*x.D z z)
            +d.L*Sill.tr x.D+d.L₁*Sill.tr x.C}

theorem gap_mark (d : Data) (x : State q) (z : Fin q) :
    gap (marked d x z) x = d.H-d.L*((q:ℝ)*x.C z z) := by
  simp only [gap,marked]; ring

theorem slope_mark (d : Data) (x : State q) (z : Fin q) :
    slope (marked d x z) x =
      d.H₁-d.L₁*((q:ℝ)*x.C z z)-d.L*((q:ℝ)*x.D z z) := by
  simp only [Sill.slope,marked]; ring

variable [NeZero q] (d : Data) (x : State q) (v : Draw q) (a : ℝ) (u : Fin q)
theorem expected_trace (A : Fin q → Fin q → ℝ) :
    (𝔼 z, (q:ℝ)*A z z) = Sill.tr A := by
  rw [← Finset.mul_expect,Fintype.expect_eq_sum_div_card,Fintype.card_fin,
    div_eq_inv_mul,← mul_assoc,mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne q)),one_mul]
  rfl

theorem gap_avg : (𝔼 z, gap (marked d x z) x) = gap d x := by
  simp_rw [gap_mark]
  rw [Finset.expect_sub_distrib,Fintype.expect_const,← Finset.mul_expect,expected_trace]
  rfl

theorem slope_avg : (𝔼 z, slope (marked d x z) x) = slope d x := by
  simp_rw [slope_mark]
  rw [Finset.expect_sub_distrib,Finset.expect_sub_distrib,Fintype.expect_const,
    ← Finset.mul_expect,expected_trace,← Finset.mul_expect,expected_trace]
  rfl

theorem first_avg (h : Leaf) :
    (𝔼 z, Leaf.value v 0 (gust (marked d x z) a x u) h) =
      Leaf.value v 0 (gust d a x u) h := by
  have ha (z : Fin q) : (marked d x z).S = d.S := rfl
  have hb (z : Fin q) : (marked d x z).B = d.B := rfl
  have hc (z : Fin q) : (marked d x z).B₁ = d.B₁ := rfl
  have hl (z : Fin q) : (marked d x z).L = d.L := rfl
  have he (z : Fin q) : (marked d x z).L₁ = d.L₁ := rfl
  cases h <;> first | exact Fintype.expect_const _ |
    simp only [Leaf.value,gust,hl,he,ha,hb,hc,Finset.expect_sub_distrib,Fintype.expect_const,
      ← Finset.expect_mul,gap_avg,slope_avg]

theorem second_avg (h : Leaf) :
    (𝔼 z, Leaf.value v 0 (wind (marked d x z) x) h) =
      Leaf.value v 0 (wind d x) h := by
  have hl (z : Fin q) : (marked d x z).L = d.L := rfl
  have he (z : Fin q) : (marked d x z).L₁ = d.L₁ := rfl
  cases h <;> first | exact Fintype.expect_const _ |
    simp only [Leaf.value,wind,hl,he,Fintype.expect_const,← Finset.expect_mul,← Finset.mul_expect,gap_avg,slope_avg]

#print axioms second_avg

end Splice
end
end Landau.Sharp
