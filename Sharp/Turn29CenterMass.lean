module
public import Sharp.Turn29CenterPay
public import Sharp.Coupon28Exposure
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

namespace Turn

namespace Center
open Landau.Sharp.Dual.Turn.Frame
variable {d n : ℕ} {x z M p : Space d} {f : Scalar d} {i j k : Fin d}
  {ν : Curve d} {t s a b T r P : ℝ}

variable {μ : Measure (Space d)} {ι : Type*} [Fintype ι]

theorem transverse_eq (k : Fin d) (z : Space d) : transverse k z = others (vSq z) k := by
  rw [← off_sum]
  exact Finset.sum_congr rfl fun i _ => by
    by_cases hi : i = k
    · subst i
      simp [off_diag]
    simp [hi,off,Ne.symm hi,vSq]

theorem label_eq {l : ℝ} (hp : ∀ i, i ≠ k → p i = l) (z : Space d) :
    pairs k (label p z) = 2*l*(order d-1)*transverse k z := by
  rw [transverse_eq,← both_incidence]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases hm : missing k i j = 0
  · rw [hm,zero_mul,zero_mul]
  obtain ⟨hi,hj,_⟩ := indices hm
  rw [label,input,hp i hi,hp j hj]
  unfold vSq
  ring

theorem temp_sum (hd : 2 ≤ d) (hs : Standard μ) (k : Fin d) :
    others (Velocity.diagonal μ) k = order d*diffusivity μ k := by
  have hq := order_pos hd
  rw [others,hs.trace,diffusivity,mul_div_cancel₀ _ hq.ne']

theorem cloud_sum (hd : 2 ≤ d) (B : Cloud ι d) (hs : Standard B.start) (k : Fin d) :
    (∑ a, B.p a * transverse k (B.z a)) = order d*diffusivity B.start k := by
  rw [← temp_sum hd hs]
  simp only [transverse_eq,others,B.diagonal_start,vSq,mul_sub,Finset.mul_sum,
    Finset.sum_sub_distrib]
  rw [Finset.sum_comm]

def spread (d : ℕ) (δ : ℝ) :=
  2*(4*δ/(d:ℝ))*(order d-1)*(order d*δ)

theorem contrast_bound (hd : 2 ≤ d) (hs : Standard μ)
    (hk : ∀ i, Velocity.diagonal μ i ≤ Velocity.diagonal μ k) (ht : 0 < t) :
    pairs k (contrast (prescribed μ t)) ≤ spread d (diffusivity μ k) := by
  rw [spread,← temp_sum hd hs,← both_incidence k (Velocity.diagonal μ)]
  refine pairs_mono fun i j hij => ?_
  obtain ⟨hi,hj,_⟩ := indices hij
  have hm := matrix_pos hd hs ht i
  have ha := cold_positive hd hs hk hi
  have hR := thermalFactor_pos d t
  have hR' := thermalFactor_le hd ht.le
  have he : prescribed μ t i - prescribed μ t j =
      thermalFactor d t*(diffusivity μ i-diffusivity μ j) := by unfold prescribed;ring
  have h₁ : thermalFactor d t^2 * diffusivity μ i ≤ prescribed μ t i := by
    unfold prescribed
    linarith only [hR',mul_nonneg (mul_nonneg hR.le (sub_nonneg.mpr hR')) ha.le]
  have hv : contrast (prescribed μ t) i j ≤
      2*(diffusivity μ i-diffusivity μ j)^2/diffusivity μ i := by
    rw [contrast,he,div_le_div_iff₀ (by positivity) ha]
    linear_combination 4*(diffusivity μ i-diffusivity μ j)^2*h₁
  have hu := supplement_small hd hs hk (fun _ => zero_lt_one) hi hj
  have hd' : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have he' : avg (fun _ : Fin d => (1:ℝ)) = 1 := by
    simp [avg,hd'.ne']
  rw [supplement,he'] at hu
  refine hv.trans ?_
  linear_combination hu/2

#print axioms cloud_sum
#print axioms contrast_bound

end Center
end Turn
end Dual
end
end Landau.Sharp
