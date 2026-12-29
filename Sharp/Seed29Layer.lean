module
public import Sharp.Seed29Rep
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Seed
variable {d : ℕ}

open Landau.Sharp.Dual Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open March (Readout)
open Flex (Mat)
open scoped Matrix
variable {n m : ℕ} {f g : Space d → ℝ} {U : Readout d}
    {A B Q : Mat d} {Y a : Space d} {i j k : Fin d}
variable {R L : ℝ} {S : Set (Readout d)}

def bounded (R : ℝ) : Set (Readout d) :=
  {U | ∃ Y Q, Wick U Y Q ∧ ‖point Y Q‖ ≤ R}

def Tame (S : Set (Readout d)) : Prop :=
  ∀ {n : ℕ} {f : Space d → ℝ}, Poly n f → ∃ c, 0 ≤ c ∧ ∀ U ∈ S, |U.eval f| ≤ c

theorem tame (R : ℝ) : Tame (bounded (d:=d) R) := by
  intro n f hf
  obtain ⟨F,hF⟩ := exists_rep hf
  obtain ⟨C,hc⟩ := (isCompact_closedBall (0 : Point d) R).exists_bound_of_continuousOn
    hF.smooth.continuous.continuousOn
  refine ⟨max C 0, le_max_right _ _,?_⟩
  rintro U ⟨Y,Q,hw,hq⟩
  rw [← hF.value hw,← Real.norm_eq_abs]
  exact (hc _ (Metric.mem_closedBall.mpr (by simpa only [dist_zero_right] using hq))).trans
    (le_max_left _ _)

def derived (A : Mat d) (a : Space d) (U : Readout d) : Readout d where
  eval f := U.eval (gen A a f)
  add := by
    intro n f g hf hg
    rw [gen_add A a hf hg,U.add (gen_poly A a hf) (gen_poly A a hg)]
  mul := by
    intro n f hf c
    rw [gen_mul A a hf c,U.mul (gen_poly A a hf)]

def layer (S : Set (Readout d)) (R : ℝ) : Set (Readout d) :=
  {V | ∃ U ∈ S, ∃ (A : Mat d) (a : Space d), (∀ i j, |A i j| ≤ R) ∧ (∀ i, |a i| ≤ R) ∧ V = derived A a U}

theorem Tame.layer (h : Tame S) (R : ℝ) : Tame (Seed.layer S R) := by
  intro n f hf
  choose B hB hb using fun i j => h ((hf.deriv_coord i).2 j)
  choose C hC hc using fun i => h ((hf.dx i).dx i)
  refine ⟨(∑ i, ∑ j, |R| * B i j) + ∑ i, |R| * C i, add_nonneg
    (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (abs_nonneg _) (hB i j))
    (Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (hC i)),?_⟩
  rintro _ ⟨U,hu,A,a,hA,ha,rfl⟩
  have hi (i) : Poly n (fun x => ∑ j, A i j*(x j*D i f x)) :=
    Poly.sum (F:=fun j x => A i j*(x j*D i f x)) _ fun j _ =>
      ((hf.deriv_coord i).2 j).smul _
  have hh : Poly n (heat a f) :=
    Poly.sum (F:=fun i x => a i*D i (D i f) x) _ fun i _ => ((hf.dx i).dx i).smul _
  change |U.eval (gen A a f)| ≤ _
  unfold gen
  rw [U.add (Poly.sum _ (fun i _ => hi i)) hh,lin_sum U _ (fun i _ => hi i)]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [lin_comb U (A i) (F:=fun j x => x j*D i f x) (hf.deriv_coord i).2]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul]
    exact mul_le_mul ((hA i j).trans (le_abs_self _)) (hb i j U hu)
      (abs_nonneg _) (abs_nonneg _)
  · unfold heat
    rw [lin_comb U a (F:=fun i => D i (D i f)) (fun i => (hf.dx i).dx i)]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul]
    exact mul_le_mul ((ha i).trans (le_abs_self _)) (hc i U hu) (abs_nonneg _) (abs_nonneg _)

#print axioms tame
#print axioms Tame.layer

end Seed
end
end Landau.Sharp
