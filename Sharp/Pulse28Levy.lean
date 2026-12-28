module
public import Sharp.Pulse28Physical
public import Sharp.ScoreLaw28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Pulse

open Landau.Dynamics Landau.Velocity.Atom AngleLaw28

variable {p z x y u δ τ R : ℝ} {k X : Space 2}

open Arc ScoreLaw28

def TreeFormula : Prop :=
  ∀ x ∈ Ioc (0:ℝ) (3/25), ∀ y ∈ Icc (0:ℝ) (3/5), ∀ N : ℕ, 0 < N →
    ∀ Z k : Space 2, coordinateCharFun (physicalMeasure N y x Z) k =
      noncentralPrefixFourier (rootQ x) (x*y) N N Z k

theorem transform_eq (ρ : Measure (Space 2)) (k : Space 2) :
    transform ρ k = coordinateCharFun ρ k :=
  (coordinateCharFun_eq_integral ρ k).symm

theorem limit_of_tests (hj : JointTest) (ht : TimeTest) (hf : TreeFormula) : WeakLimit := by
  intro r hr hx y hy Z φ hφ hc
  have hs : scale r ∈ Ioc (0:ℝ) (3/25) := ⟨(scale_range hr).1,hx.le⟩
  have hy' := Ioc_subset_Icc_self hy
  have hd := parameter_product hs hy
  have hq := (root_range hs hy').clock_domain
  refine coordinateCharFun_tendsto_pairing _ _
    (fun n => physical_prob hs hy' (Nat.succ_pos n) Z) ((physical_linear 0 hd Z).prob r hr.le)
    ?_ φ hφ hc
  intro k
  rw [← transform_eq]
  have hh := (physical_iteration hj ht hr hx hy Z k).comp (tendsto_add_atTop_nat 1)
  apply hh.congr'
  filter_upwards [] with n
  simp only [Function.comp_apply,hf _ hs _ hy' _ (Nat.succ_pos n),
    arcFourierIter_eq_noncentralPrefix _ _ _ _ hq (Nat.succ_pos n)]

theorem planar_from_tests (hj : JointTest) (ht : TimeTest) (hf : TreeFormula)
    (hb : LocalDomination) : Twin.bestConstant 2 = 3 :=
  planar_of_domination (limit_of_tests hj ht hf) hb

#print axioms limit_of_tests
#print axioms planar_from_tests

end Pulse

end
end Landau.Sharp
