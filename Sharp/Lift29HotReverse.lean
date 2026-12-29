module
public import Sharp.Lift29HotFace
public import Sharp.Lift29HotWeight
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096

namespace Dual
open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

namespace SplitHeat
namespace Hot
open Turn
variable {d n m : ℕ} {x z M p : Space d} {f g : Scalar d} {i j k : Fin d}
  {ν : Curve d} {μ : Measure (Space d)} {t s a b T r P l c v u : ℝ}

variable {W : Form d} {F : ℝ}

def spinTotal (k : Fin d) (f : Scalar d) : Scalar d :=
  fun x => ∑ i, rot k i (D i f) x

theorem spin_map (W : Form d) (k : Fin d) (f : Scalar d) :
    W (spinTotal k f) = ∑ i ∈ Finset.univ.erase k, W (rot k i (D i f)) := by
  have he : spinTotal k f = ∑ i, rot k i (D i f) := by
    funext x
    rw [Finset.sum_apply]
    rfl
  rw [he,map_sum,← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ k)]
  rw [show rot k k (D k f) = 0 by ext; simp [rot],map_zero,add_zero]

theorem size (hd : 2 ≤ d) (k : Fin d) :
    ((Finset.univ.erase k).card:ℝ) = order d := by
  rw [show (Finset.univ.erase k).card = d-1 by simp [Finset.card_erase_of_mem],
    Nat.cast_sub (by omega),Nat.cast_one]
  rfl

theorem reverse_total (hd : 2 ≤ d) (ht : Tails μ) (hw : Capacity μ W F)
    (hp : ∀ i, 0 < p i) (hl : ∀ i, i ≠ k → p i = l) (hf : Poly n f) (c : ℝ) :
    0 ≤ 2/order d*(∫ x, reverseBoxes k p c f x ∂μ) + 4/order d*W (spinTotal k f) +
      2*l*(F - 2*(1/p k)*W (D k f) - c*W (fun x => x k)) := by
  have h (i) (hi : i ∈ Finset.univ.erase k) := reverse_one hw (hp i)
    (Finset.mem_erase.mp hi).1 hf c
  have hh := Finset.sum_nonneg h
  have he : (∫ x, reverseBoxes k p c f x ∂μ) =
      ∑ i ∈ Finset.univ.erase k, ∫ x, axialBox i p c f x k ∂μ := by
    unfold reverseBoxes
    rw [integral_finsetSum _ (fun i _ => ht.poly (axialBox_poly i k p c hf)),
      ← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ k)]
    simp [axialBox]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← he,
    ← spin_map,← Finset.sum_mul] at hh
  have hl' : (∑ i ∈ Finset.univ.erase k, p i) = order d*l := by
    rw [Finset.sum_congr rfl (g:=fun _ => l) (fun i hi => hl i (Finset.mem_erase.mp hi).1),
      Finset.sum_const,nsmul_eq_mul,size hd k]
  rw [hl'] at hh
  have hq := order_pos hd
  have H := mul_nonneg (show 0 ≤ 2/order d by positivity) hh
  rw [show 4/order d = 2/order d*2 by ring,show 2*l = 2/order d*(order d*l) by field_simp]
  linarith only [H]

#print axioms reverse_total

end Hot
end SplitHeat
end Dual
end
end Landau.Sharp
