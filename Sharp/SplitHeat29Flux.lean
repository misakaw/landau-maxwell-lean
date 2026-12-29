module
public import Sharp.SplitHeat29Single
public import Sharp.SplitHeat29Boxes
public import Sharp.Aniso29Axis
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Dual
open Landau.Dynamics Landau.Velocity.Atom Landau.Angular
variable {n m l : ℕ} {f g : Space d → ℝ} {i j k : Fin d}

namespace SplitHeat
open Turn

variable {M p : Space d} {c u v : ℝ}

variable {I : Space d}

def flux (k : Fin d) (p : Space d) (v : ℝ) (i : Fin d) :=
  if i=k then 0 else 4*(1/order d)*v*p k*(1/p i)

def fee (k : Fin d) (p : Space d) (c v : ℝ) (I : Space d) :=
  (2/order d)*∑ i ∈ Finset.univ.erase k, p k*(2*v*c+4*v^2*I i)

def boxes (k : Fin d) (p : Space d) (c : ℝ) (f : Scalar d) (x : Space d) :=
  ∑ i, axialBox k p c f x i

theorem boxes_poly (k : Fin d) (p : Space d) (c : ℝ) (hf : Poly n f) :
    Poly ((n+1)*2) (boxes k p c f) :=
  Poly.sum (F:=fun i x => axialBox k p c f x i) Finset.univ fun i _ =>
    axialBox_poly k i p c hf

theorem div_poly (k : Fin d) (hf : Poly n f) : Poly n (Delta.rotDiv k f) :=
  Poly.sum (F:=fun i => D i (Delta.rotGrad k i f)) _ fun i _ =>
    ((hf.dx k).spin k i).dx i

theorem erase_flux (k : Fin d) (p : Space d) (v : ℝ) (g : Space d) :
    2*∑ i, flux k p v i * g i =
      (2/order d)*∑ i ∈ Finset.univ.erase k, 4*v*p k*(1/p i)*g i := by
  rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ k)]
  simp only [flux,ite_true,zero_mul,add_zero,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [ite_eq_right (Finset.mem_erase.mp hi).1]
  ring

theorem axial_integral_sum [IsProbabilityMeasure μ] (ht : Tails μ)
    (hb : ∀ i, i ≠ k → ScoreBound μ i (I i)) (hp : 0 < p k)
    (hf : Poly n f) (c v : ℝ) :
    -4*v*(∫ x, Delta.rotDiv k f x ∂μ) ≤ (∫ x, boxes k p c f x ∂μ) +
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
    axial_square ht (hb i (Finset.mem_erase.mp hi).1) (Finset.mem_erase.mp hi).1 hp hf c v
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at hs
  unfold Delta.rotDiv boxes
  have hi (i : Fin d) : Integrable (D i (Delta.rotGrad k i f)) μ :=
    ht.poly (((hf.dx k).spin k i).dx i)
  have ha (i : Fin d) : Integrable (fun x => axialBox k p c f x i) μ :=
    ht.poly (axialBox_poly k i p c hf)
  rw [integral_finsetSum _ (fun i _ => hi i),integral_finsetSum _ (fun i _ => ha i),
    ← Finset.sum_erase_add Finset.univ (fun i => ∫ x, axialBox k p c f x i ∂μ) (Finset.mem_univ k)]
  simp_rw [he]
  have hz : (∫ x, axialBox k p c f x k ∂μ) = 0 := by simp [axialBox]
  rw [hz,add_zero,Finset.sum_neg_distrib]
  linarith only [hs]

#print axioms axial_integral_sum

end SplitHeat
end Dual
end
end Landau.Sharp
