module
public import Sharp.Drift28Pool
public import Sharp.Drift28Clock
public import Sharp.Drift28Limit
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

open Landau.Velocity.Walk

namespace Delta.Gauge

open Turn

variable [NeZero d] {G : Gauge} {A : Scheme d} {k : Fin d}
    {ι : Type*} [Fintype ι] {B : Cloud ι d}
    {C : ℝ → ℝ} {u : ι → Scalar d}

structure Terminal (G : Gauge) (A : Scheme d) (B : Cloud ι d)
    (k : Fin d) (t : ℝ) (C : ℝ → ℝ) : Prop where
  dim : 2 ≤ d
  standard : Standard B.start
  rich : Rich B.start
  positive : 0 < t
  speed : 0 < A.u t
  matrix_eq : A.M = prescribed B.start
  weights : ∀ i, 0 < A.p t i
  bound : ∀ {n} (f : ι → Scalar d), (∀ i, Poly n (f i)) → 0 ≤ G.total A B k C t f

theorem physical {X : Clock} (hX : X.Valid t)
    (hd : 2 ≤ d) (hr : Rich B.start)
    (hv : MomentFlow ν) (he : ν 0 = B.start) (ht : 0 < t)
    (hk : ∀ i, Velocity.diagonal B.start i ≤ Velocity.diagonal B.start k)
    {p : Space d} (hp : ∀ i, 0 < p i) (hl : Level k p)
    (h : G.Valid (X.scheme B.start k p t) t)
    (h₀ : G.start (evolve p t 0) B.start k ≤ C 0)
    (hC : ContinuousOn C (Icc 0 t))
    (hD : ∀ s ∈ Ioc 0 t, ∃ r, HasDerivAt C r s ∧
      G.due (X.scheme B.start k p t) B.start k p t s ≤ r) :
    G.Terminal (X.scheme B.start k p t) B k t C := by
  have hs : Standard B.start := he ▸ hv.normal 0 le_rfl
  have hy := X.ready hX hd hs hp hl
  refine ⟨hd,hs,hr,ht,hX.positive _ ⟨ht,le_rfl⟩,rfl,
    hy.valid.weights _ ⟨ht.le,le_rfl⟩,?_⟩
  exact fun f hf => polynomial h hy hs hr rfl (X.trace hd hs hr hk hp t)
    (account hv he hr h₀ hC hD) ht.le f hf

theorem Terminal.smooth (h : G.Terminal A B k t C) (E : Experiment d)
    (hu : TagLogs B t u) (f : ι → Scalar d)
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) (hm : ∀ i c, MemLp (X c (f i)) 2 (law (u i))) :
    0 ≤ C t + ∑ i, B.p i * G.score E A B.start (B.z i) (Shift.off k (B.z i)) t (u i) (f i) := by
  have hs (i : ι) : ∃ (N : ℕ → ℕ) (F : ℕ → Scalar d), (∀ j, Poly (N j) (F j)) ∧
      Tendsto (fun j => G.value A B.start (B.z i) (Shift.off k (B.z i)) t (F j))
        atTop (𝓝 (G.score E A B.start (B.z i) (Shift.off k (B.z i)) t (u i) (f i))) := by
    have hh := CommonLinear.prescribed_law h.dim h.standard (dirac_second (B.z i)) zero_lt_one
    have hh' : IsProbabilityMeasure (tagFlow B i t) := hh.prob _ h.positive.le
    have : IsProbabilityMeasure (law (u i)) := (hu i).2 ▸ hh'
    exact limit G E A h.dim h.standard h.rich h.positive h.speed _ _ (hu i).1 (hu i).2 (hf i) (hm i)
  choose N F hN hF using hs
  have hl := (tendsto_finsetSum Finset.univ (fun i _ => (hF i).const_mul (B.p i))).const_add (C t)
  apply ge_of_tendsto' hl
  intro j
  exact h.bound (n:=∑ i, N i j) (fun i => F i j)
    fun i => (hN i j).mono (Finset.single_le_sum (f:=fun i => N i j)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ _))

#print axioms physical
#print axioms Terminal.smooth

end Delta.Gauge

end Dual

end
end Landau.Sharp
