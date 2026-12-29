module
public import Sharp.Vista29Strip
public import Sharp.Vista29Label
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Vista
variable {d : ℕ}

open Dual.SplitHeat.Rectangle Dual.SplitHeat.BeamModel Landau.Dynamics Landau.Velocity.Walk
variable {t j a b δ : ℝ}
open Dual.SplitHeat
variable {w P B y v f : ℝ}
open Landau.Velocity.Atom Landau.Angular Landau.Paper Landau.Paper.TwoBeamAudit
variable {k : Fin d} {z : Space d} {ι : Type*} [Fintype ι] {C : Cloud ι d}

def loadAt (k : Fin d) (t : ℝ) (z : Space d) := Hot.transverse k z/scale t

def hotAt (δ t : ℝ) (k : Fin d) (z : Space d) := z k/normFactor d δ t

def coldAt (δ t : ℝ) (k : Fin d) (z : Space d) : Space d :=
  (1/(normFactor d δ t * Real.sqrt (clock (beta d) t))) • Shift.off k z

def spreadAt (δ t : ℝ) (k : Fin d) (z : Space d) :=
  1+beta d*hotAt δ t k z^2

theorem load_nonneg (hd : 4 ≤ d) (ht : 0 < t) (k : Fin d) (z : Space d) :
    0 ≤ loadAt k t z :=
  div_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (order_pos (d:=d) (by omega)).le) (positive ht).le

theorem spread_one (hd : 4 ≤ d) (δ t : ℝ) (k : Fin d) (z : Space d) :
    1 ≤ spreadAt δ t k z :=
  le_add_of_nonneg_right (mul_nonneg (small hd).1.le (sq_nonneg _))

theorem Strip.cold_bound (h : Strip d t δ w) (k : Fin d) (z : Space d) :
    beta d * (1+beta d) * r2 (coldAt δ t k z) ≤ loadAt k t z := by
  have hj := (small h.dim).1
  have hs := positive h.time
  have hc := hs.trans_le (clock_bounds h.time (Ioc_subset_Icc_self (small h.dim))).1
  obtain ⟨hn,_,hl⟩ := norm_bounds h.dim h.time (Ioc_subset_Icc_self h.range)
  have hr : 0 ≤ r2 (Shift.off k z) := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have he : Hot.transverse k z = beta d * r2 (Shift.off k z) := by
    rw [Hot.transverse,beta,one_div,div_eq_inv_mul]
  rw [coldAt,r2_smul,div_pow,one_pow,mul_pow,Real.sq_sqrt hc.le,loadAt,he]
  field_simp
  linarith only [hl,mul_le_mul_of_nonneg_left hl (mul_nonneg hj.le hr),
    mul_le_mul_of_nonneg_left hl hr]

theorem Strip.load_sum (h : Strip d t (diffusivity C.start k) w) (hs : Standard C.start) :
    ∑ i, C.p i * loadAt k t (C.z i) = (1+beta d)*w := by
  have ht := positive h.time
  simp only [loadAt,← mul_div_assoc,← Finset.sum_div]
  rw [Hot.transverse_sum (by have := h.dim;omega) hs,h.value]
  field_simp

theorem Strip.motion_sum (h : Strip d t (diffusivity C.start k) w) (hs : Standard C.start) :
    ∑ i, C.p i * (travelTime t * loadAt k t (C.z i)) = mass (beta d) (travelTime t) w := by
  rw [mass,← h.load_sum hs,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

#print axioms Strip.cold_bound
#print axioms Strip.motion_sum

end Vista
end
end Landau.Sharp
