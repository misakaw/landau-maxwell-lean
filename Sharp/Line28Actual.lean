module
public import Sharp.Line28Price
public import Sharp.Line28Compare
public import Sharp.Beam28Lift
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

namespace Line
open Delta Two
variable {k i j : Fin d} {x c v A Y Z B T : ℝ}

open Landau.Velocity.Walk

variable {R : Clock} {G : Gauge} {P Q P' Q' : ℝ → ℝ} {w z : ℝ}

structure Test (d : ℕ) (R : Clock) (G : Gauge) (T : ℝ)
    (P Q : ℝ → ℝ) (w z : ℝ) : Prop where
  clock : R.Valid T
  initial : G.H 0 = 0
  diff : ∀ s ∈ Icc 0 T, HasDerivAt G.H (G.D s) s
  pure : G.κ = 0
  top : ∃ A, Tendsto (fun s => Line.top d s (R.u s) (G.H s)) (𝓝[>] (0:ℝ)) (𝓝 A)
  low : ∃ Y, Tendsto (fun s => Line.low d s (R.u s) (G.H s)) (𝓝[>] (0:ℝ)) (𝓝 Y)
  pos : 0 < w ∧ 0 < z
  admissible : 2*G.H T ≤ w ∧ 2*G.H T ≤ z
  cost : rate w (G.H T) (P T) (U d T) + order d * rate z (G.H T) (Q T) (V d T) ≤
    credit d T (R.u T)

theorem Test.cloud [NeZero d] {ι : Type*} [Fintype ι] {C : Cloud ι d}
    (ha : Test d R G t P Q w z) (hb : Barrier d R G t P Q P' Q')
    (hv : MomentFlow ν) (he : ν 0 = C.start) (hk : AxialData C.start k) (ht : 0 < t) :
    ScaledD ν t ≤ (d:ℝ)+1 := by
  have hd := hv.dim
  have hs : Standard C.start := he ▸ hv.normal 0 le_rfl
  have hm (i : Fin d) : Velocity.diagonal C.start i ≤ Velocity.diagonal C.start k := by
    rw [show Velocity.diagonal C.start k = (d:ℝ) from hk]
    exact hs.second_bound i
  have hp := positive ha.pos.1 ha.pos.2 k
  have hl : Turn.Level k (axis k (1/w) (1/z)) :=
    fun i j hi hj => by simp [axis,hi,hj]
  have hG : G.Valid (R.scheme C.start k (axis k (1/w) (1/z)) t) t :=
    ⟨ha.initial,ha.diff,ha.clock.positive⟩
  obtain ⟨_,hu⟩ := ha.top
  obtain ⟨_,hl'⟩ := ha.low
  have hi := start hd hs hk ha.pure hu hl'
  have h₀ : MinDiffusion C.start 0 := ⟨le_rfl,zero_le_one,hs.diffusivity_nonneg hd⟩
  have hh := (hb.compare hd hs hk hp ha.pure hi).estimate (U:=0)
    ha.clock hG hv he ht hm h₀ hp hl (Or.inr ha.pure)
    (by simp [ha.pure]) (Line.admissible ha.admissible.1 ha.admissible.2 k)
  rw [ha.pure,packet,Line.price hd hs hk,zero_mul,add_zero] at hh
  apply Delta.scale_bound ht (ha.clock.positive _ ⟨ht,le_rfl⟩)
  have hg := ha.cost
  unfold credit at hg
  linarith only [hh,hg]

theorem Test.bound (ha : Test d R G t P Q w z) (hb : Barrier d R G t P Q P' Q')
    (hv : MomentFlow ν) (hk : AxialData (ν 0) k) (ht : 0 < t) :
    ScaledD ν t ≤ (d:ℝ)+1 := by
  have hd := hv.dim
  let : NeZero d := ⟨by omega⟩
  obtain ⟨E,_,_,_⟩ := universal_realization hd
  by_contra! hx
  obtain ⟨ρ,hρ,hfew,hdiag,hu⟩ := atomic_violation E hd hv ht (by positivity) hx
  have : IsProbabilityMeasure ρ := hρ.prob
  obtain ⟨_,_,C,hC⟩ := FewAtoms.cloud hfew hρ.prob
  have hc : AxialData C.start k := by
    rw [AxialData,hC,hdiag]
    exact hk
  obtain ⟨hν,he⟩ := E.velocity_solution hρ hd
  exact hu.not_ge (ha.cloud hb hν (he.trans hC.symm) hc ht)

#print axioms Test.cloud
#print axioms Test.bound

end Line

end Dual

end
end Landau.Sharp
