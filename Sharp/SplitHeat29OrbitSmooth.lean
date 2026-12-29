module
public import Sharp.SplitHeat29OrbitLimit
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

namespace Orbit

open Landau.Velocity.Walk

variable [NeZero d] {G : Profile} {A : Scheme d} {T : ℝ}
    {ι : Type*} [Fintype ι] {B : Cloud ι d} {C : ℝ → ℝ}

variable {u : ι → Scalar d}

def total (G : Profile) (A : Scheme d) (B : Cloud ι d) (k : Fin d)
    (C : ℝ → ℝ) (t : ℝ) (f : ι → Scalar d) :=
  C t + ∑ i, B.p i * value G A B.start (B.z i) (Shift.off k (B.z i)) k t (f i)

structure Terminal (G : Profile) (A : Scheme d) (B : Cloud ι d)
    (k : Fin d) (t : ℝ) (C : ℝ → ℝ) : Prop where
  dim : 2 ≤ d
  standard : Standard B.start
  rich : Rich B.start
  positive : 0 < t
  speed : 0 < A.u t
  matrix_eq : A.M = prescribed B.start
  weights : ∀ i, 0 < A.p t i
  bound : ∀ {n} (f : ι → Scalar d), (∀ i, Poly n (f i)) → 0 ≤ total G A B k C t f

theorem Terminal.smooth (h : Terminal G A B k t C) (E : Experiment d)
    (hu : TagLogs B t u) (f : ι → Scalar d)
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) (hm : ∀ i c, MemLp (X c (f i)) 2 (law (u i))) :
    0 ≤ C t + ∑ i, B.p i * score G E A B.start (B.z i) (Shift.off k (B.z i)) k t (u i) (f i) := by
  have hs (i : ι) : ∃ (N : ℕ → ℕ) (F : ℕ → Scalar d), (∀ j, Poly (N j) (F j)) ∧
      Tendsto (fun j => value G A B.start (B.z i) (Shift.off k (B.z i)) k t (F j))
        atTop (𝓝 (score G E A B.start (B.z i) (Shift.off k (B.z i)) k t (u i) (f i))) := by
    have hh := CommonLinear.prescribed_law h.dim h.standard (dirac_second (B.z i)) zero_lt_one
    have hh' : IsProbabilityMeasure (tagFlow B i t) := hh.prob _ h.positive.le
    have : IsProbabilityMeasure (law (u i)) := (hu i).2 ▸ hh'
    exact limit G E A k h.dim h.standard h.rich h.positive h.speed _ _ (hu i).1 (hu i).2 (hf i) (hm i)
  choose N F hN hF using hs
  have hl := (tendsto_finsetSum Finset.univ (fun i _ => (hF i).const_mul (B.p i))).const_add (C t)
  apply ge_of_tendsto' hl
  intro j
  exact h.bound (n:=∑ i, N i j) (fun i => F i j)
    fun i => (hN i j).mono (Finset.single_le_sum (f:=fun i => N i j)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ _))

#print axioms Terminal.smooth

end Orbit

end SplitHeat
end Dual
end
end Landau.Sharp
