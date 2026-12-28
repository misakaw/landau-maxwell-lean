module
public import Sharp.Residual28Cont
public import Sharp.Residual28Tax
public import Sharp.Residual28Force
public import Sharp.Reserve28Reduction
public import Sharp.Drift28Price
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Dual

open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

variable {n m l : ℕ} {f g : Space d → ℝ} {i j : Fin d}

namespace Delta

variable {R : Clock} {G : Gauge} {k : Fin d} {p : Space d} {T : ℝ}
    {P Q : ℝ → Space d} {L : ℝ}

def billAt (R : Clock) (G : Gauge) (μ : Measure (Space d)) (k : Fin d)
    (p : Space d) (T : ℝ) (P : ℝ → Space d) (L s : ℝ) :=
  allowance μ k s (R.u s) (G.H s) G.κ (evolve p T s) (P s) + L*s

def rent (R : Clock) (_G : Gauge) (μ : Measure (Space d)) (k : Fin d)
    (p : Space d) (T s : ℝ) :=
  Turn.extra k (Turn.provision μ p T (Velocity.diagonal μ)) (R.c s) s

def penalty (R : Clock) (G : Gauge) (μ : Measure (Space d)) (k : Fin d) (s : ℝ) :=
  forcing μ k s (R.u s) (R.c s) (G.H s) (G.D s) G.κ

structure Comparison (R : Clock) (G : Gauge) (μ : Measure (Space d)) (k : Fin d)
    (p : Space d) (T : ℝ) (P Q : ℝ → Space d) (L : ℝ) : Prop where
  initial : Initial R G μ k
  base : ∀ i, 0 ≤ P 0 i
  cont : ∀ i, ContinuousOn (fun s => P s i) (Icc 0 T)
  diff : ∀ s ∈ Ioc 0 T, ∀ i, HasDerivAt (fun t => P t i) (Q s i) s
  price : ∀ s ∈ Ioc 0 T,
    (∑ i, evolve p T s i * (loss (P s) i + penalty R G μ k s i - Q s i)) +
      rent R G μ k p T s ≤ L

theorem Comparison.zero (hc : Comparison R G μ k p T P Q L)
    (hd : 2 ≤ d) (ht : 0 ≤ T) (hp : ∀ i, 0 < p i)
    (hR : R.Valid T) (hG : G.Valid (R.scheme μ k p T) T) :
    G.start (evolve p T 0) μ k ≤ billAt R G μ k p T P L 0 := by
  rw [billAt,mul_zero,add_zero,hR.initial,hG.initial]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [floor_initial,mul_assoc]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (hc.base _))
    (evolve_pos hd hp ht i).le

theorem Comparison.continuous (hc : Comparison R G μ k p T P Q L)
    (hd : 2 ≤ d) (hs : Standard μ)
    (hR : R.Valid T) (hG : G.Valid (R.scheme μ k p T) T) :
    ContinuousOn (billAt R G μ k p T P L) (Icc 0 T) := by
  apply ContinuousOn.add _ (continuousOn_const.mul continuousOn_id)
  exact continuousOn_finsetSum _ fun i _ =>
    (show ContinuousOn (fun s => evolve p T s i) (Icc 0 T) from fun s _ =>
      (evolve_deriv hd p T s i).continuousAt.continuousWithinAt).mul
        ((hc.cont i).add (floor_cont hd hs hR hG hc.initial i))

theorem Comparison.rate (hc : Comparison R G μ k p T P Q L)
    (hd : 2 ≤ d) (hs : Standard μ)
    (hR : R.Valid T) (hG : G.Valid (R.scheme μ k p T) T) (ht : t ∈ Ioc 0 T) :
    ∃ r, HasDerivAt (billAt R G μ k p T P L) r t ∧
      G.due (R.scheme μ k p T) μ k p T t ≤ r := by
  let F := fun s i => P s i + floor μ k s (R.u s) (G.H s) G.κ i
  let W := fun i => Q t i + slopeFloor μ k t (R.u t) (R.c t) (G.H t) (G.D t) G.κ i
  have he : ∀ i, HasDerivAt (fun s => F s i) (W i) t := fun i =>
    (hc.diff _ ht i).add (floor_diff hd hs k i (hR.derivative t (Ioc_subset_Icc_self ht))
      (hG.derivative t (Ioc_subset_Icc_self ht)) ht.1 G.κ)
  refine ⟨_,(evolve_pair hd p T t he).add ((hasDerivAt_id' t).const_mul L),?_⟩
  rw [mul_one,due_eq hd hs _ _ _ _ _ (hR.positive _ ht)]
  have ha := hc.price t ht
  have hb (i : Fin d) : evolve p T t i *
      (loss (P t) i + penalty R G μ k t i - Q t i) =
      evolve p T t i * tax μ k t (R.u t) (R.c t) (G.H t) (G.D t) G.κ i -
      evolve p T t i * (W i - loss (F t) i) := by
    unfold F W penalty forcing
    rw [loss_add]
    ring
  simp only [hb,Finset.sum_sub_distrib,rent] at ha
  linarith only [ha]

#print axioms Comparison.rate

end Delta

end Dual

end
end Landau.Sharp
