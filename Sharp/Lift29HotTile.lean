module
public import Sharp.Lift29HotOutlay
public import Sharp.Lift29HotCov
public import Sharp.Lift29HotModel
public import Sharp.SplitHeat29OrbitPotential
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

variable {A : Scheme d} {L : ℝ → ℝ} {W : ℝ → Form d} {H : ℝ → ℝ}


def tile (A : Scheme d) (k : Fin d) (x : Space d) (P : ℝ) (W : ℝ → Form d) :
    Path d where
  W s := coef A k P s • W s
  e s := coef A k P s • arm k x
  variance s := (coef A k P s)^2*(s*(transverse k x/2))
  paid := outlay P (transverse k x) (coef A k P)

theorem tile_rate (ha : A.Valid T) (hp : Prices A k T L)
    (hc : A.c = Orbit.clock.c) (hu : A.u = Orbit.clock.u)
    (hw : Model W A.M ν k (arm k x) T)
    (hν : Law A.M ν) (hprob : ∀ s, 0 ≤ s → IsProbabilityMeasure (ν s))
    (hm : ∀ s ∈ Icc 0 T, ∀ i, firstMoment (ν s) i = Real.exp (-2*s)*x i)
    (P : ℝ) (ht : t ∈ Ioc 0 T) :
    HasDerivAt (tile A k x P W).paid
      (addedRate A (ν t) ((tile A k x P W).W t) k t (L t)
        ((tile A k x P W).variance t) ((tile A k x P W).e t)) t := by
  have hi := Ioc_subset_Icc_self ht
  have hr := ha.weights t hi k
  have := hprob t ht.1.le
  apply (outlay_rate P (transverse k x) hr (L t) (coef_rate ha hp ht P)).congr_deriv
  dsimp only [tile,addedRate,LinearMap.smul_apply,smul_eq_mul]
  rw [hw.eqn.first ha.dim hν hi hm,mul_comm (2/order d) (A.p t k),mul_assoc (A.p t k),
    arm_toll (fun i => hν.integrable (Poly.variable i) _ ht.1.le) (hm t hi),
    hc,hu]
  exact outlay_value _ _ hr (exp_pair t) (a:=coef A k P t) (P:=P) rfl

theorem tile_valid (ha : A.Valid T) (hp : Prices A k T L)
    (hc : A.c = Orbit.clock.c) (hu : A.u = Orbit.clock.u)
    (hw : Model W A.M ν k (arm k x) T)
    (hν : Law A.M ν) (hprob : ∀ s, 0 ≤ s → IsProbabilityMeasure (ν s))
    (hm : ∀ s ∈ Icc 0 T, ∀ i, firstMoment (ν s) i = Real.exp (-2*s)*x i)
    (hP : 0 < P) : (tile A k x P W).Valid A ν k T L := by
  have hθ := coef_cont ha P k
  refine ⟨hw.eqn.scale hθ (fun s hs => coef_rate ha hp hs P),?_,?_,?_,
    outlay_init _ _ _,outlay_cont _ _ hθ,fun _ ht => tile_rate ha hp hc hu hw hν hprob hm P ht⟩
  · intro s hs
    have hz : varianceRate (arm k x) = transverse k x/2 := by
      rw [varianceRate,arm_norm,transverse]
      ring
    have hh : Capacity (ν s) (W s) (s*varianceRate (arm k x)) := hw.capacity s hs
    rw [hz] at hh
    have hr := ha.weights s (Ioc_subset_Icc_self hs) k
    intro n f hf l hl
    exact scaled_capacity hh (a:=coef A k P s) (by unfold coef; positivity) hf l hl
  · intro s _
    simp [tile,arm_zero]
  intro i
  exact hθ.mul continuousOn_const

#print axioms tile_valid

end Hot
end SplitHeat
end Dual
end
end Landau.Sharp
