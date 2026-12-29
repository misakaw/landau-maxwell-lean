module
public import Sharp.Glide29Packet
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Vane
variable {d : ℕ}

open Flex AngleMix Sway Glide
open scoped Matrix
variable {n : ℕ} {w : Fin n → ℝ} {C : Fin n → Mat d} {c L B : ℝ}
  {P : Packet d} {k : Fin d}

theorem mean_bv (h : Proper w C) (Y : Fin n → Space d)
    (hb : ∀ j, ∑ i, w i * (C i)⁻¹ j j ≤ B) : BVBound (law w C Y) (1+B) := by
  have hc (j : Fin d) (i : Fin n) : Integrable (D j (kernel C Y i)) := by
    rw [h.normal_derivative]
    exact (score_mean_one (h.spd i) (Y i) j).integrable.neg
  have hi (j : Fin d) : Integrable (D j (law w C Y)) := by
    rw [h.gradient]
    exact integrable_finsetSum _ fun i _ => (hc j i).const_mul _
  refine ⟨⟨h.integrable Y,fun X => (h.pos Y X).le⟩,h.smooth Y,(h.integral Y).le,hi,?_⟩
  intro j
  have ht (i : Fin n) := (hc j i).abs.const_mul (w i)
  apply le_trans (b:=∫ X, ∑ i, w i * |D j (kernel C Y i) X|)
  · apply integral_mono (hi j).abs (integrable_finsetSum _ fun i _ => ht i)
    intro X
    rw [h.gradient]
    exact (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl
      (fun i _ => by rw [abs_mul,abs_of_nonneg (h.wt i)]))
  rw [integral_finsetSum _ (fun i _ => ht i)]
  simp only [integral_const_mul,h.normal_derivative,abs_neg]
  refine (Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (gaussian_variation (h.spd i) (Y i) j) (h.wt i)).trans ?_
  simp only [mul_add,mul_one,Finset.sum_add_distrib,h.tot]
  exact add_le_add le_rfl (hb j)

/-- The axial cap is uniform over words. In the other coordinates
only the prior average of the precision is constrained. -/
structure Control (P : Packet d) (k : Fin d) (c L B : ℝ) : Prop where
  proper : Proper P.w P.Q
  axis : ∀ i, (P.Q i)⁻¹ k k ≤ c
  motion : ∑ i, P.w i * (P.H i)^2 ≤ L
  avg : ∀ j, ∑ i, P.w i * (P.Q i)⁻¹ j j ≤ B

theorem Control.bv (h : Control P k c L B) : BVBound P.density (1+B) :=
  mean_bv h.proper P.Y h.avg

theorem Control.regular (h : Control P k c L B) :
    Regular k P.density (P.score k) c (3*c^2) :=
  h.proper.score_regular P.Y h.axis

theorem Control.some_bound (h : Control P k c L B) : ∃ u, P.Bounded u L := by
  let F (i : Fin P.size) (j : Fin d) := |(P.Q i)⁻¹ j j|
  refine ⟨∑ i, ∑ j, F i j, h.proper,?_,h.motion⟩
  intro i j
  have ha (a b) : 0 ≤ F a b := abs_nonneg _
  exact (le_abs_self _).trans ((Finset.single_le_sum (f:=F i)
    (fun b _ => ha i b) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f:=fun a => ∑ b, F a b)
        (fun a _ => Finset.sum_nonneg fun b _ => ha a b) (Finset.mem_univ i)))

#print axioms mean_bv
#print axioms Control.some_bound

end Vane
end
end Landau.Sharp
