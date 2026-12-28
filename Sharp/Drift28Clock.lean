module
public import Sharp.Coupon28Trace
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

namespace Delta

open Turn

structure Clock where
  u : ℝ → ℝ
  c : ℝ → ℝ

namespace Clock

structure Valid (X : Clock) (T : ℝ) : Prop where
  initial : X.u 0 = 0
  positive : ∀ t ∈ Ioc 0 T, 0 < X.u t
  derivative : ∀ t ∈ Icc 0 T, HasDerivAt X.u (X.c t) t
  cont : ContinuousOn X.c (Icc 0 T)

def scheme (X : Clock) (μ : Measure (Space d)) (k : Fin d) (p : Space d) (T : ℝ) :
    Scheme d := { track μ (star k) p T with u := X.u, c := X.c }

variable {X : Clock} {T : ℝ} {p : Space d} {k : Fin d}

theorem ready (h : X.Valid T) (hd : 2 ≤ d) (hs : Standard μ)
    (hp : ∀ i, 0 < p i) (hl : Level k p) : Ready (X.scheme μ k p T) k T := by
  have hh := Turn.ready hd hs hp hl T
  have hv := hh.valid
  exact ⟨⟨hd,hv.mask,h.initial,hv.matrix,hv.positive,hv.weights,hv.adjoint,h.derivative,
    h.cont⟩,rfl,hh.level⟩

theorem trace [NeZero d] (X : Clock) {ι : Type*} [Fintype ι] {B : Cloud ι d}
    (hd : 2 ≤ d) (hs : Standard B.start) (hr : Rich B.start)
    (hk : ∀ i, Velocity.diagonal B.start i ≤ Velocity.diagonal B.start k)
    (hp : ∀ i, 0 < p i) (T : ℝ) (a : ι) :
    Trace (X.scheme B.start k p T) (tagFlow B a) k T
      (provision B.start p T (vSq (B.z a))) := by
  have hx := physical_trace hd hs hr hk hp T a
  refine ⟨hx.law,hx.prob,hx.second,fun i j hij => ?_⟩
  have hi := hx.turn i j hij
  exact ⟨hi.initial,hi.cont,hi.rate⟩

def basic : Clock := ⟨Axial.timeX,fun t => Axial.r (Axial.timeX t)⟩

theorem valid_basic (T : ℝ) : basic.Valid T where
  initial := by simp [basic,Axial.timeX]
  positive _ ht := Axial.timeX_pos ht.1
  derivative t _ := Axial.timeX_deriv t
  cont := by simp only [basic,Axial.timeX,Axial.r];fun_prop

#print axioms ready
#print axioms trace

end Clock
end Delta

end Dual

end
end Landau.Sharp
