module
public import Sharp.FrameLaw29Separate
public import Sharp.Observation29Prior
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace FrameLaw
variable {d : ℕ}

open Landau.Sharp.Dual Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open March (Readout Grid)
open Flex (Mat)
open scoped Matrix BigOperators
variable {k : Fin d} {n m : ℕ} {p q : Space d → ℝ}
    {f g : Mat d → Space d → ℝ} {A : Mat d} {U V : Readout d}
    {T δ ξ v : ℝ} {G : ℕ → Grid T} {ν : Measure (Space d)}
open Branch (Word)
open Roll (Pair Sign)
open Observation (base hidden)
variable {x : Space d} {a : ℕ → ℝ} {S : ℕ → Readout d} {O : ℕ → Mat d}

def read (hν : Chime.Moments ν) : Readout d where
  eval p := ∫ x, p x ∂ν
  add := by intro _ _ _ hp hq; exact integral_add (hν hp) (hν hq)
  mul := by intro _ _ _ a; exact integral_const_mul a _

def conditional (k : Fin d) (x : Space d) (δ ξ : ℝ) (g : Grid T) (c : Word g.size (Pair d)) :
    Readout d where
  eval := base k x δ ξ g c
  add := by
    intro n p q hp hq
    simp only [Observation.base,Seed.lin_add _ hp hq,Finset.expect_add_distrib]
  mul := by
    intro n p hp a
    simp only [Observation.base,Readout.mul _ hp,Finset.mul_expect]

theorem Separated.continuous_eval (hf : Separated f) (U : Readout d) :
    Continuous (fun O => U.eval (f O)) := by
  induction hf with
  | pure hb ha =>
    simp only [U.mul ha]
    exact hb.mul continuous_const
  | add hu hv hi hj =>
    obtain ⟨n,hn⟩ := hu.poly
    obtain ⟨m,hm⟩ := hv.poly
    simp only [Seed.lin_add U (hn _) (hm _)]
    exact hi.add hj

def Tracks (S : ℕ → Readout d) (U : Readout d) : Prop :=
  ∀ ⦃n f⦄, Poly n f → Tendsto (fun i => (S i).eval f - U.eval f) atTop (𝓝 0)

theorem Separated.difference (hf : Separated f)
    (ho : ∀ i, Hinge.Fixed k (O i)) (hs : Tracks S U) :
    Tendsto (fun i => (S i).eval (f (O i))-U.eval (f (O i))) atTop (𝓝 0) := by
  induction hf with
  | @pure b a n hb ha =>
    obtain ⟨M,hM⟩ := (Hinge.fixed_compact k).exists_bound_of_continuousOn hb.continuousOn
    simp only [Readout.mul _ ha,← mul_sub]
    have hu := (hs ha).abs.const_mul M
    rw [abs_zero,mul_zero] at hu
    refine squeeze_zero_norm (fun i => ?_) hu
    rw [norm_mul,Real.norm_eq_abs ((S i).eval a - U.eval a)]
    exact mul_le_mul_of_nonneg_right (hM _ (ho i)) (abs_nonneg _)
  | add hf hg hi hj =>
    obtain ⟨n,hn⟩ := hf.poly
    obtain ⟨m,hm⟩ := hg.poly
    simp only [Seed.lin_add _ (hn _) (hm _),add_sub_add_comm]
    simpa only [zero_add] using hi.add hj

#print axioms Separated.continuous_eval
#print axioms Separated.difference

end FrameLaw
end
end Landau.Sharp
