module
public import Sharp.TagSplice28
public import Sharp.ClockTag
public import Mathlib.Probability.Kernel.Composition.MeasureComp
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

open Landau.Velocity.Atom ProbabilityTheory

namespace Restart

def coeff (μ : Measure (Space d)) (a t : ℝ) := prescribed μ (a+t)

theorem cont (μ : Measure (Space d)) (a : ℝ) (i : Fin d) :
    Continuous (fun t => coeff μ a t i) :=
  (prescribed_cont μ i).comp (continuous_const.add continuous_id')

def system (μ : Measure (Space d)) (a : ℝ) : Walk.System d :=
  maxwellSystem (coeff μ a) (cont μ a)

theorem affine (μ : Measure (Space d)) (a : ℝ) : (system μ a).Affine := by
  constructor
  · intro x y c
    change (-2:ℝ) • (x+c • y) - (-2:ℝ) • x = c • ((-2:ℝ) • y - (-2:ℝ) • (0:Space d))
    module
  · rintro (i|⟨i,j⟩) t x y c
    · simp [system,maxwellSystem,maxwellNoise]
    · ext k
      simp only [system,maxwellSystem,maxwellNoise,spinVec,Pi.smul_apply,Pi.add_apply,
        Pi.sub_apply,Pi.zero_apply,smul_eq_mul]
      ring

variable [NeZero d] {ι : Type*} [Fintype ι] {A : Cloud ι d}

def tail (hd : 2 ≤ d) (hs : Standard A.start) (ha : 0 < a) (k : ι) : Curve d :=
  letI : IsProbabilityMeasure (tagFlow A k a) :=
    (Cloud.tagged_branches hs hd zero_lt_one k).1.prob a ha.le
  (system A.start a).curve (tagFlow A k a) 1

theorem continued (hd : 2 ≤ d) (hs : Standard A.start) (ha : 0 < a) :
    A.Branches (fun k => splice a (tagFlow A k) (tail hd hs ha k)) := by
  intro k
  have hv : LinearLaw (prescribed A.start) (tagFlow A k) :=
    (Cloud.tagged_branches hs hd zero_lt_one k).1
  have := hv.prob a ha.le
  have hw : LinearLaw (coeff A.start a)
      ((system A.start a).curve (tagFlow A k a) 1) :=
    (affine A.start a).controlled.linearLaw (hv.second a ha.le) zero_lt_one hd
      (fun t ht _ hφ => tagResidual_op hd (cont A.start a)
        (hs.prescribed_allowed hd (add_nonneg ha.le ht)).1 hφ)
  refine ⟨linear ha (prescribed_cont A.start) hv hw (Walk.System.curve_zero _ _),?_⟩
  exact (left (tagFlow A k) (tail hd hs ha k) ha.le).trans
    (Cloud.tagged_branches hs hd zero_lt_one k).2

theorem law (hd : 2 ≤ d) (hs : Standard A.start) (ha : 0 < a) (hab : a < b)
    (k : ι) :
    tail hd hs ha k (b-a) = tagFlow A k b := by
  have h := (continued hd hs ha).tagged
    (Cloud.tagged_branches hs hd zero_lt_one) hs hd k (ha.trans hab).le
  have : IsProbabilityMeasure (tagFlow A k a) :=
    (Cloud.tagged_branches hs hd zero_lt_one k).1.prob a ha.le
  have hz : tail hd hs ha k 0 = tagFlow A k a := Walk.System.curve_zero _ _
  rw [right hz hab.le] at h
  exact h

end Restart

variable [NeZero d] {ι : Type*} [Fintype ι] {A : Cloud ι d}

/-- A single Markov transition transports every labelled branch between
the two times. The time-dependent covariance is shared, with its original
clock shifted by the starting time. -/
theorem tag_restart_kernel (E : Experiment d) (hd : 2 ≤ d) (hs : Standard A.start)
    (ha : 0 < a) (hab : a < b) :
    ∃ κ : Kernel (Space d) (Space d), IsMarkovKernel κ ∧
      ∀ k, κ ∘ₘ tagFlow A k a = tagFlow A k b := by
  let F := E.flow (Restart.affine A.start a) (b-a)
  have hF : Measurable F := E.flow_meas _ _
  let K := Kernel.id ×ₖ (Kernel.const (Space d) E.P)
  have hm : Measurable (F ∘ Prod.swap) := hF.comp measurable_swap
  refine ⟨K.map (F ∘ Prod.swap),?_,fun k => ?_⟩
  · exact Kernel.IsMarkovKernel.map _ hm
  have hv : LinearLaw (prescribed A.start) (tagFlow A k) :=
    (Cloud.tagged_branches hs hd zero_lt_one k).1
  have := hv.prob a ha.le
  rw [← Measure.map_comp _ K hm]
  unfold K
  rw [← Measure.compProd_eq_comp_prod,Measure.compProd_const,
    ← Measure.map_map hF measurable_swap,Measure.prod_swap]
  unfold F
  rw [E.flow_law _ (hv.second _ ha.le) (sub_nonneg.mpr hab.le)]
  exact Restart.law hd hs ha hab k

#print axioms tag_restart_kernel

end
end Landau.Sharp
