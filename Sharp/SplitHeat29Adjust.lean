module
public import Sharp.SplitHeat29Charge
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


variable {N q I : Space d}

def adjusted (N : Space d) (u : ℝ) (H : Space d) : Space d :=
  fun i => N i + H i/u

theorem work_adjust (M N p q : Space d) (c : ℝ) (hu : u ≠ 0)
    (H : Space d) (f : Scalar d) (x : Space d) :
    work M (adjusted N u H) p q c u f x = work M N p q c u f x - 2*heat H f x := by
  have hh : heat (adjusted N u H) f x = heat N f x + heat H f x / u := by
    simp only [heat,adjusted,add_mul,Finset.sum_add_distrib,Finset.sum_div,div_mul_eq_mul_div]
  rw [work,work,hh]
  field_simp
  ring

theorem heat_add (F G : Space d) (f : Scalar d) (x : Space d) :
    heat (F+G) f x = heat F f x + heat G f x := by
  simp only [heat,Pi.add_apply,add_mul,Finset.sum_add_distrib]

def correction (k : Fin d) (p : Space d) (v : ℝ) (f : Scalar d) (x : Space d) :=
  2*heat (flux k p v) f x + 8*(1/order d)*v*Delta.rotDiv k f x

theorem correction_poly (k : Fin d) (p : Space d) (v : ℝ) (hf : Poly n f) :
    Poly n (correction k p v f) :=
  ((heat_poly _ hf).smul 2).add ((div_poly k hf).smul _)

theorem correction_bound [IsProbabilityMeasure μ] (hd : 2 ≤ d) (ht : Tails μ)
    (hb : ∀ i, i ≠ k → ScoreBound μ i (I i)) (hp : 0 < p k)
    (hf : Poly n f) (c v : ℝ) :
    0 ≤ (2/order d)*(∫ x, boxes k p c f x ∂μ) +
      (∫ x, correction k p v f x ∂μ) + fee k p c v I := by
  unfold correction
  rw [integral_add ((ht.poly (heat_poly _ hf)).const_mul _)
    ((ht.poly (div_poly k hf)).const_mul _),integral_const_mul,integral_const_mul]
  linarith only [flux_bound hd ht hb hp hf c v]

#print axioms work_adjust
#print axioms correction_bound

end SplitHeat
end Dual
end
end Landau.Sharp
