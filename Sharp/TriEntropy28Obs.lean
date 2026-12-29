module
public import Sharp.TriEntropy28TagCap
public import Sharp.TriEntropy28CovCap
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped Matrix ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 4096

namespace TriEntropy
open TriBayes TriGauss AngleMix

variable {n : ℕ} {w : Fin n → ℝ}

open Landau.Dynamics Landau.Velocity.Atom Landau.Velocity.Walk
open Landau.Angular Landau.Sharp.Dual Landau.Sharp.Dual.Prompt
open TriMoment TriMoment.Rotation
variable {ι : Type} [Fintype ι] {A : Cloud ι 3} {μ : Measure (Space 3)}
variable {s t l δ η : ℝ}

variable {p : ι → ℝ} {v : ι → Tag} {u ε : ℝ}

open TriMoment.Angular (angle)
variable {N : ℕ} {z q Q : ℝ}

open scoped MatrixOrder
variable {a b c d : ℝ}

def scoreCap (a b : ℝ) := 3*a*(1+b)

theorem coord_r2 (X : Point3) (j : Fin 3) : |X j| ≤ 1+r2 X := by
  have hs : (X j)^2 ≤ r2 X :=
    Finset.single_le_sum (s:=Finset.univ) (f:=fun i => (X i)^2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ j)
  apply abs_le.mpr
  constructor <;> linarith only [hs,sq_nonneg (X j-1),sq_nonneg (X j+1),sq_nonneg (X j)]

theorem component_bound {P : TriGauss.Mat} {Y : Point3}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : MatCap a P⁻¹) (hy : VecCap b Y)
    (X : Point3) (j : Fin 3) :
    |score P Y X j| ≤ scoreCap a b*(1+r2 X) := by
  have hd (i : Fin 3) : |(X-Y) i| ≤ (1+b)*(1+r2 X) := by
    have ht := (abs_sub (X i) (Y i)).trans (add_le_add (coord_r2 X i) (hy i))
    rw [Pi.sub_apply]
    linarith only [ht,mul_nonneg hb (r2_nonneg X)]
  change |∑ i, P⁻¹ j i*(X-Y) i| ≤ _
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have ht := Finset.sum_le_sum (s:=Finset.univ) fun i _ => show
      |P⁻¹ j i*(X-Y) i| ≤ a*((1+b)*(1+r2 X)) by
    rw [abs_mul]
    exact mul_le_mul (hp j i) (hd i) (abs_nonneg _) ha
  refine ht.trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,scoreCap]
  norm_num
  ring

theorem Proper.obs_cap {C : Fin n → TriGauss.Mat} {Y : Fin n → Point3}
    (h : Proper w C) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : ∀ i, MatCap a (C i)⁻¹) (hy : ∀ i, VecCap b (Y i)) :
    ObsCap (scoreCap a b) (observation w C Y) := by
  have hr := h.regular Y
  constructor
  · intro j
    exact (Bayes.post_smooth hr.pos hr.smooth
      (T:=fun i X => field C Y i X j) (fun i => hr.scoreSmooth i j)).continuous.neg
  intro X j
  rw [observation,observedNegativeScore3,abs_neg,posterior_eq_sum_weights]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have ht := Finset.sum_le_sum (s:=Finset.univ) fun i _ => show
      |posteriorWeight w (kernel C Y) i X * field C Y i X j| ≤
      posteriorWeight w (kernel C Y) i X * (scoreCap a b*(1+r2 X)) by
    rw [abs_mul,abs_of_nonneg ((hr.pos X).weights i)]
    exact mul_le_mul_of_nonneg_left (component_bound ha hb (hc i) (hy i) X j) ((hr.pos X).weights i)
  rw [← Finset.sum_mul,posteriorWeight_sum _ _ _ (hr.pos X).pos.ne',one_mul] at ht
  exact ht

theorem VecCap.rotate {X Y : Point3} (hx : VecCap a X) (hy : VecCap a Y) (z : ℝ) :
    VecCap (a+a) (rotateTest X Y z) := by
  have ha := (abs_nonneg _).trans (hx 0)
  exact ((hx.scale _).add (hy.scale _)).enlarge (add_le_add
    ((mul_le_mul_of_nonneg_right (Real.abs_cos_le_one z) ha).trans_eq (one_mul _))
    ((mul_le_mul_of_nonneg_right (Real.abs_sin_le_one z) ha).trans_eq (one_mul _)))

theorem Band.origin_cap (h : Band a u l) (hn : 0 < N) (w : Tag)
    (F : Rotation.Phase N) (i : Draw N) :
    VecCap (3*rangeBound a w) (origin (Rotation.root u) w F i) := by
  rw [origin_cos]
  have hp := h.leg_cap hn w.perp (plane N i)
  rw [bound_perp] at hp
  refine ((h.axis hn w (plane N i)).add ((h.leg_cap hn w (plane N i)).rotate hp _)).enlarge ?_
  exact le_of_eq (by ring)

theorem Band.obs (h : Band a u l) (hn : 0 < N) (w : Tag) (F : Rotation.Phase N) :
    ObsCap (scoreCap (box a) (3*rangeBound a w))
      (observation (chance N) (commonCov (Rotation.root u) l N) (origin (Rotation.root u) w F)) :=
  (common_proper h.width hn h.frac).obs_cap (box_nonneg a)
    (by linarith only [range_one h.left w]) (h.inv_cap hn) (h.origin_cap hn w F)

#print axioms Proper.obs_cap
#print axioms Band.obs

end TriEntropy
end
end Landau.Sharp
