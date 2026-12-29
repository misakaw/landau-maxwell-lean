module
public import Sharp.Lift29HotUnique
public import Sharp.Lift29HotCloud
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

variable [NeZero d] {ι : Type*} [Fintype ι] {B : Cloud ι d} {A : Scheme d}
    {G : Profile} {C L : ℝ → ℝ} {W V : ι → ℝ → Form d}


/-- Single-valued observable, determined by the given initial cloud
and time. In the physical range the defining set is a singleton. -/
def payment (B : Cloud ι d) (k : Fin d) (T : ℝ) :=
  sInf {a | ∃ W, Laws W B k T ∧ a = cross B k T W}

theorem payment_eq (h : Laws W B k T) (hd : 2 ≤ d) (hs : Standard B.start) (ht : 0 < T) :
    payment B k T = cross B k T W := by
  have he : {a | ∃ V, Laws V B k T ∧ a = cross B k T V} = {cross B k T W} := by
    ext a
    constructor
    · rintro ⟨V,hv,rfl⟩
      exact cross_unique hv h hd hs ht
    intro ha
    exact ⟨W,h,ha⟩
  rw [payment,he,csInf_singleton]

open Turn.Center

/-- An estimate on the true scaled dissipation, at arbitrary positive
time. No auxiliary weighted law is requested as input. -/
theorem matched [Nonempty ι]
    (hd : 2 ≤ d) (hv : MomentFlow ν) (he : ν 0 = B.start) (ht : 0 < T)
    (hk : ∀ i, Velocity.diagonal B.start i ≤ Velocity.diagonal B.start k)
    {p : Space d} (hp : ∀ i, 0 < p i) (hl : Level k p)
    (h : G.Valid (Orbit.clock.scheme B.start k p T) T)
    (hκ : G.κ = 0) {δ : ℝ} (hm : MinDiffusion B.start δ)
    {P : ℝ → ℝ}
    (hc : ∀ s ∈ Ioc 0 T, ∀ i, i ≠ k → evolve p T s i = L s)
    (hP : ∀ s ∈ Ioc 0 T, ∀ i, evolve p T s i ≤ P s)
    (h₀ : G.toGauge.start (evolve p T 0) B.start k ≤ C 0)
    (hC : ContinuousOn C (Icc 0 T))
    (hD : ∀ s ∈ Ioc 0 T, ∃ r, HasDerivAt C r s ∧
      Cooling.cost G (Orbit.clock.scheme B.start k p T) B.start k (L s) (P s) s
        (chordInfo B.start δ ((d:ℝ)/order d) s) ≤ r)
    (hmatch : ∀ i, 1/p i = 2*G.shift k T i) :
    ScaledD ν T ≤ C T +
      ((∑ i, (2*Delta.α B.start k T (Orbit.clock.u T) 0 0 i -
        p i*Delta.floor B.start k T (Orbit.clock.u T) (G.shift k T i) 0 i)) -
        benefit B.start k T (Orbit.clock.u T) (G.shift k T) p
          (T*Real.exp (-2*T)*diffusivity B.start k)) +
      payment B k T + cost (p k) T (diffusivity B.start k) := by
  have hs : Standard B.start := he ▸ hv.normal 0 le_rfl
  obtain ⟨W,hw⟩ := laws hd hs ht k
  let A := Orbit.clock.scheme B.start k p T
  have hf : Finish G A B k T C (paths A k T B W) :=
    finish hw hd hv he ht hk hp hl h hκ hm hc hP h₀ hC hD
  have ha : A.p T = p := evolve_top p T
  have hv' := hf.matched hv he (by rw [ha]; exact hmatch)
  obtain ⟨h₁,h₂,h₃⟩ := paths_total hw hd hs ht (hf.weights k)
  rw [h₁,h₂,h₃,ha,show A.u = Orbit.clock.u from rfl,Orbit.scaled] at hv'
  rw [payment_eq hw hd hs ht]
  exact hv'

#print axioms payment_eq
#print axioms matched

end Hot
end SplitHeat
end Dual
end
end Landau.Sharp
