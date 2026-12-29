module
public import Sharp.Vane29BV
public import Sharp.Seed29Mixture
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
open Landau.Sharp.Dual Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open Seed (Wick gaussian gaussian_wick)
variable {U : March.Readout d} {Y : Space d} {Q : Mat d}

theorem wick_first (hw : Wick U Y Q) (k : Fin d) :
    U.eval (fun x => x k) = Y k := by
  have he (j : Fin d) : (D j (fun _ : Space d => (1:ℝ))) = fun _ => 0 :=
    funext fun _ => D_const _ _ _
  simpa only [he,U.zero,hw.const,mul_one,mul_zero,Finset.sum_const_zero,add_zero] using
    hw.coord (Poly.const 0 1) k

theorem wick_second (hw : Wick U Y Q) (k : Fin d) :
    U.eval (fun x => x k ^ 2) = Y k ^ 2 + Q k k := by
  have he (j : Fin d) : (D j (fun x : Space d => x k)) =
      fun _ => if j=k then 1 else 0 := funext fun _ => D_coord _ _ _
  simp only [sq,hw.coord (Poly.variable k),wick_first hw,he,hw.const]
  simp

theorem lower_second (hp : Proper P.w P.Q) (k : Fin d) :
    ∑ i, P.w i * P.Q i k k ≤ (∫ x, (x k)^2 ∂P.prob) := by
  let F (i : Fin P.size) := gaussian (P.Y i) (hp.spd i)
  have hw (i) : Wick (F i) (P.Y i) (P.Q i) := gaussian_wick _ _
  rw [← Seed.mixture_law (P:=P) hp hw ((Poly.variable k).pow 2)]
  change _ ≤ ∑ i, P.w i * (F i).eval (fun x => x k ^ 2)
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hp.wt i)
  rw [wick_second (hw i)]
  exact le_add_of_nonneg_left (sq_nonneg _)

theorem control (hp : Proper P.w P.Q) (hk : ∀ i, (P.Q i)⁻¹ k k ≤ 1)
    (hc : ∀ i b, b ≠ k → (P.Q i)⁻¹ b b ≤ P.Q i k k)
    (hm : ∑ i, P.w i * (P.H i)^2 ≤ L)
    (hn : 1 ≤ B) (hb : (∫ x, (x k)^2 ∂P.prob) ≤ B) :
    Control P k 1 L B := by
  refine ⟨hp,hk,hm,fun j => ?_⟩
  by_cases hj : j = k
  · subst j
    exact (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (hk i) (hp.wt i)).trans (by simpa only [mul_one,hp.tot] using hn)
  exact (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (hc i j hj) (hp.wt i)).trans ((lower_second hp k).trans hb)

#print axioms lower_second
#print axioms control

end Vane
end
end Landau.Sharp
