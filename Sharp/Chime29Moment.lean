module
public import Sharp.Chime29Expansion
public import Sharp.Glide29Packet
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Chime
variable {d : ℕ}

open HighLaw28 (phase)
variable {μ : Measure (Space d)} {ρ : ℕ → Measure (Space d)} {n m : ℕ} {k : Space d}
open Landau.Sharp.Dual
open Glide Flex
variable {L c : ℝ} {B : Packet d} {R : ℕ → Packet d} {f : Space d → ℝ}

theorem variable_growth (i : Fin d) : HasPolynomialGrowthD (fun x : Space d => x i) 1 := by
  refine ⟨1,zero_le_one,fun x => ?_⟩
  have hx : x i ^ 2 ≤ r2 x :=
    Finset.single_le_sum (f:=fun j => x j ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  rw [Real.norm_eq_abs,one_mul,pow_one,abs_le]
  constructor <;> linarith only [hx,sq_nonneg (x i-1),sq_nonneg (x i+1)]

theorem poly_growth (hf : Poly n f) : HasPolynomialGrowthD f n := by
  induction hf with
  | const n a => exact HasPolynomialGrowthD.constant _ _
  | add _ _ hh hl => exact hh.add hl
  | smul a _ hh => exact hh.const_mul a
  | step _ hh =>
      simpa only [mul_one] using hh.mul (HasPolynomialGrowthD.constant 1 1)
  | @coord i n f _ hh =>
      simpa only [Nat.add_comm 1 n] using (variable_growth i).mul hh

theorem prob (h : B.Bounded c L) : IsProbabilityMeasure B.prob := by
  constructor
  change densityMeasure (Sway.law B.w B.Q B.Y) Set.univ = 1
  rw [densityMeasure,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (h.proper.integrable B.Y)
      (ae_of_all _ (fun x => (h.proper.pos B.Y x).le)),h.proper.integral,ENNReal.ofReal_one]

theorem moments (h : B.Bounded c L) : Moments B.prob := by
  intro n f hf
  have ht := h.proper.regular B.Y
  have hs := integrable_numerator_of_envelopesD (w:=B.w) ht.tail
    (f:=fun _ => f) (fun _ => poly_growth hf) (fun i =>
      ((ht.smooth i).continuous.mul hf.smooth.continuous).aestronglyMeasurable)
  apply (h.proper.dens B.Y).integrable_iff.mpr
  simpa only [Sway.law,AngleMix.numerator,AngleMix.density,Finset.sum_mul] using hs

theorem weight_poly : Poly 2 (Walk.weight (d:=d)) := by
  have hp : Poly 2 (fun x : Space d => ∑ i, x i^2) :=
    Poly.sum (F:=fun i x => x i^2) Finset.univ (fun i _ => (Poly.variable i).pow 2)
  exact (Poly.const 2 1).add hp

#print axioms moments
#print axioms prob

end Chime
end
end Landau.Sharp
