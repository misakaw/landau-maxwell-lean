module
public import Sharp.Lift29HotShift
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

variable {I : Space d}

def extraBox (k : Fin d) (p : Space d) (c : ℝ) (z : Space d) (f : Scalar d) (x : Space d) :=
  ∑ i ∈ Finset.univ.erase k, added k i p c (z i) f x

theorem extra_poly (k : Fin d) (p : Space d) (c : ℝ) (z : Space d) (hf : Poly n f) :
    Poly (n+1) (extraBox k p c z f) :=
  Poly.sum (F:=fun i => added k i p c (z i) f) _ fun i _ => added_poly k i p c (z i) hf

theorem sum_shift [IsProbabilityMeasure μ] (ht : Tails μ)
    (hb : ∀ i, i ≠ k → ScoreBound μ i (I i)) (hp : 0 < p k)
    (hf : Poly n f) (c v : ℝ) (z : Space d) :
    -4*v*(∫ x, Delta.rotDiv k f x ∂μ) ≤ (∫ x, boxes k p c f x ∂μ) + (∫ x, extraBox k p c z f x ∂μ) +
      (∑ i ∈ Finset.univ.erase k, 4*v*p k*(1/p i)*(∫ x, D i (D i f) x ∂μ)) +
      ∑ i ∈ Finset.univ.erase k, p k*(2*v*c + 4*v^2*I i) := by
  have he (i : Fin d) : (∫ x, D i (Delta.rotGrad k i f) x ∂μ) =
      -(∫ x, D i (rot i k (D k f)) x ∂μ) := by
    rw [Delta.rotGrad,rot_flip i k]
    have hh : (fun x => -rot i k (D k f) x) =
        (fun x => (-1:ℝ)*rot i k (D k f) x) := by ext;ring
    rw [hh]
    have hh' (x : Space d) : D i (fun y => (-1:ℝ)*rot i k (D k f) y) x =
        -D i (rot i k (D k f)) x := by
      rw [D_mul i x (f:=fun _ => -1) contDiff_const (((hf.dx k).spin i k).smooth),
        D_const,zero_mul,zero_add,neg_one_mul]
    simp_rw [hh',integral_neg]
  have hs := Finset.sum_le_sum (s:=Finset.univ.erase k) fun i hi =>
    shifted_axial ht (hb i (Finset.mem_erase.mp hi).1) (Finset.mem_erase.mp hi).1 hp hf c v (z i)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at hs
  unfold Delta.rotDiv boxes extraBox
  have hi (i : Fin d) : Integrable (D i (Delta.rotGrad k i f)) μ :=
    ht.poly (((hf.dx k).spin k i).dx i)
  have ha (i : Fin d) : Integrable (fun x => axialBox k p c f x i) μ :=
    ht.poly (axialBox_poly k i p c hf)
  rw [integral_finsetSum _ (fun i _ => ht.poly (added_poly k i p c (z i) hf)),
    integral_finsetSum _ (fun i _ => hi i),integral_finsetSum _ (fun i _ => ha i),
    ← Finset.sum_erase_add Finset.univ (fun i => ∫ x, axialBox k p c f x i ∂μ) (Finset.mem_univ k)]
  simp_rw [he]
  have hz : (∫ x, axialBox k p c f x k ∂μ) = 0 := by simp [axialBox]
  rw [hz,add_zero,Finset.sum_neg_distrib]
  linarith only [hs]

theorem shift_flux [IsProbabilityMeasure μ] (hd : 2 ≤ d) (ht : Tails μ)
    (hb : ∀ i, i ≠ k → ScoreBound μ i (I i)) (hp : 0 < p k)
    (hf : Poly n f) (c v : ℝ) (z : Space d) :
    -8*(1/order d)*v*(∫ x, Delta.rotDiv k f x ∂μ) ≤
      (2/order d)*((∫ x, boxes k p c f x ∂μ) + (∫ x, extraBox k p c z f x ∂μ)) +
      2*(∫ x, heat (flux k p v) f x ∂μ) + fee k p c v I := by
  rw [heat_integral ht _ hf,erase_flux,fee]
  have hq := order_pos hd
  have he := mul_le_mul_of_nonneg_left (sum_shift ht hb hp hf c v z)
    (by positivity : 0 ≤ 2/order d)
  rw [show -8*(1/order d)*v = 2/order d*(-4*v) by ring, mul_assoc]
  rw [mul_add, mul_add] at he
  exact he

theorem translated [IsProbabilityMeasure μ] (hd : 2 ≤ d) (ht : Tails μ)
    (hb : ∀ i, i ≠ k → ScoreBound μ i (I i)) (hp : 0 < p k)
    (hf : Poly n f) (c v : ℝ) (z : Space d) :
    0 ≤ (2/order d)*((∫ x, boxes k p c f x ∂μ) + (∫ x, extraBox k p c z f x ∂μ)) +
      (∫ x, correction k p v f x ∂μ) + fee k p c v I := by
  unfold correction
  rw [integral_add ((ht.poly (heat_poly _ hf)).const_mul _)
    ((ht.poly (div_poly k hf)).const_mul _),integral_const_mul,integral_const_mul]
  linarith only [shift_flux hd ht hb hp hf c v z]

#print axioms translated

end Hot
end SplitHeat
end Dual
end
end Landau.Sharp
