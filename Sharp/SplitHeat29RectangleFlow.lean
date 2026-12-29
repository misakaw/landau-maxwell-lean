module
public import Sharp.SplitHeat29RectangleState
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

namespace SplitHeat

namespace Rectangle
open Turn Two Landau.Velocity.Walk BeamModel
open Landau.Sharp.Digits.Vector.Axial
variable {T x y z j u U w P B K D M R₀ : ℝ}

variable {w z : ℝ} {G : Profile} {k : Fin d} {C : ℝ → ℝ}

theorem cloud_balance [NeZero d] {ι : Type*} [Fintype ι] {B : Cloud ι d}
    (h : BeamModel.Trial d G T w z C) (hv : MomentFlow ν) (he : ν 0 = B.start)
    (hk : AxialData B.start k) (ht : 0 < T) :
    ScaledD ν T ≤ BeamModel.principal d T (Orbit.clock.u T) + C T := by
  have hd := hv.dim
  have hs : Standard B.start := he ▸ hv.normal 0 le_rfl
  let p := Dual.axis k w z
  let S := Orbit.clock.scheme B.start k p T
  have hp (i : Fin d) : 0 < p i := by
    unfold p Dual.axis
    split
    · exact h.weights.1
    exact h.weights.2
  have hl : Level k p := fun i j hi hj => by simp [p,Dual.axis,hi,hj]
  have hm (i : Fin d) : Velocity.diagonal B.start i ≤ Velocity.diagonal B.start k :=
    (hs.second_bound i).trans_eq hk.symm
  have hx := Orbit.clock_valid T
  have hg : G.Valid S T := ⟨⟨h.initial,h.side,hx.positive⟩,h.origin,h.axis⟩
  have h₀ : MinDiffusion B.start 0 := ⟨le_rfl,zero_le_one,hs.diffusivity_nonneg hd⟩
  have hinit : G.toGauge.start (evolve p T 0) B.start k ≤ path G d w z T 0 + C 0 := by
    simpa [Delta.Gauge.start,h.pure,path_zero] using h.start
  have hh := Profile.physical hx hd (rich hd hs) hv he ht hm hp hl hg h₀
    (C:=fun t => path G d w z T t + C t) hinit (h.continuous hd hs hk)
    (fun _ hs' => h.cover hd hs hk hs')
  have hm' : ∀ i, 1/S.p T i = 2*G.shift k T i := by
    change ∀ i, 1/evolve p T T i = _
    rw [evolve_top]
    intro i
    unfold p Dual.axis Profile.shift two
    split
    · exact h.matchH
    exact h.matchC
  have hh' := hh.matched hv he h.pure hm'
  have hp' : (Orbit.clock.scheme B.start k p T).p T = p := evolve_top _ _
  rw [hp',path_top] at hh'
  unfold p at hh'
  rw [end_pair hd hs hk] at hh'
  rw [← Orbit.scaled]
  apply le_trans hh'
  change baseValue d T (Orbit.clock.u T) w z (G.axial T) (G.H T) + C T +
    (BeamModel.principal d T (Orbit.clock.u T) - baseValue d T (Orbit.clock.u T) w z (G.axial T) (G.H T)) ≤ _
  linarith

#print axioms cloud_balance

end Rectangle

end SplitHeat
end Dual
end
end Landau.Sharp
