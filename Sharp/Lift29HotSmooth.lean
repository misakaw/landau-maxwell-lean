module
public import Sharp.Lift29HotLimit
public import Sharp.Lift29HotSegment
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096

namespace Dual
open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

namespace SplitHeat
namespace Hot
open Turn
variable {d n m : ℕ} {x z M p : Space d} {f g : Scalar d} {i j k : Fin d}
  {ν : Curve d} {μ : Measure (Space d)} {t s a b T r P l c v u : ℝ}

variable [NeZero d] {G : Profile} {A : Scheme d}
    {ι : Type*} [Fintype ι] {B : Cloud ι d} {C : ℝ → ℝ}
    {R : ι → Path d} {w : ι → Scalar d}

/-- The weighted inequality at the terminal time. A separate
representation on L² is required only at the endpoint. -/
structure Finish (G : Profile) (A : Scheme d) (B : Cloud ι d)
    (k : Fin d) (t : ℝ) (C : ℝ → ℝ) (R : ι → Path d) : Prop where
  dim : 2 ≤ d
  standard : Standard B.start
  rich : Rich B.start
  positive : 0 < t
  speed : 0 < A.u t
  matrix_eq : A.M = prescribed B.start
  weights : ∀ i, 0 < A.p t i
  act : ∀ i, Represented ((R i).W t) (tagFlow B i t)
  centered : ∀ i, (R i).W t (fun _ => 1) = 0
  bound : ∀ {n} (f : ι → Scalar d), (∀ i, Poly n (f i)) → 0 ≤ total G A B k C R t f

def atScore (G : Profile) (A : Scheme d) (k : Fin d) (R : Path d) (t : ℝ)
    (w f : Scalar d) :=
  Dual.terminal (G.matrix A k t) (A.p t) (A.u t) w f - 2*R.W t (D k f) + R.paid t

theorem Finish.approximate (h : Finish G A B k t C R)
    (hu : TagLogs B t w) (i : ι)
    (hf : ContDiff ℝ ∞ f) (hm : ∀ c, MemLp (X c f) 2 (law (w i))) :
    ∃ (N : ℕ → ℕ) (F : ℕ → Scalar d), (∀ j, Poly (N j) (F j)) ∧
      Tendsto (fun j => amount G A (tagFlow B i) k (R i) t (F j))
        atTop (𝓝 (atScore G A k (R i) t (w i) f)) := by
  have hh := CommonLinear.prescribed_law h.dim h.standard (dirac_second (B.z i)) zero_lt_one
  have hh' : IsProbabilityMeasure (tagFlow B i t) := hh.prob _ h.positive.le
  have : IsProbabilityMeasure (law (w i)) := (hu i).2 ▸ hh'
  have hp : Tails (law (w i)) := (hu i).2 ▸ h.rich.tail (B.z i) t h.positive
  have hd : Detect (law (w i)) := (hu i).2 ▸ h.rich.detect (B.z i) t h.positive
  have hW : Represented ((R i).W t) (law (w i)) := (hu i).2 ▸ h.act i
  obtain ⟨N,F,hF,hl⟩ := weighted_limit hp hd (hu i).1 hW (G.matrix A k t) (A.p t)
    (A.u t) k hf hm
  refine ⟨N,F,hF,(hl.add_const ((R i).paid t)).congr fun j => ?_⟩
  rw [amount,G.energy_eq A k h.dim h.speed (hF j).smooth,(hu i).2]

theorem Finish.smooth (h : Finish G A B k t C R)
    (hu : TagLogs B t w) (f : ι → Scalar d)
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) (hm : ∀ i c, MemLp (X c (f i)) 2 (law (w i))) :
    0 ≤ C t + ∑ i, B.p i * atScore G A k (R i) t (w i) (f i) := by
  choose N F hN hF using fun i => h.approximate hu i (hf i) (hm i)
  have hl := (tendsto_finsetSum Finset.univ (fun i _ => (hF i).const_mul (B.p i))).const_add (C t)
  apply ge_of_tendsto' hl
  intro j
  exact h.bound (n:=∑ i, N i j) (fun i => F i j)
    fun i => (hN i j).mono (Finset.single_le_sum (f:=fun i => N i j)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ _))

#print axioms Finish.smooth

end Hot
end SplitHeat
end Dual
end
end Landau.Sharp
