module
public import Sharp.Lift29HotKick
public import Sharp.Lift29HotReset
public import Sharp.SplitHeat29Transport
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

variable {G : Profile} {A : Scheme d} {F : ℝ → Scalar d}

def affine (hn : 2 ≤ n) (q w : ℝ → Space d) (t : ℝ) : Trial d n :=
  ⟨Dual.offset (q t) (w t),(offset_poly _ _).mono hn⟩

theorem affine_cont {ι : Type*} [Fintype ι] {q w : ℝ → Space d}
    (hn : 2 ≤ n) (hq : ∀ i, ContinuousOn (fun t => q t i) (Icc 0 T))
    (hw : ∀ i, ContinuousOn (fun t => w t i) (Icc 0 T)) (B : Module.Basis ι ℝ (Trial d n)) :
    ContinuousOn (fun t => B.equivFun (affine hn q w t)) (Icc 0 T) := by
  let R : Fin d → Trial d n := fun i => ⟨fun x => x i, (Poly.variable i).mono (by omega)⟩
  have he (t : ℝ) : affine hn q w t = source hn q t + ∑ i, w t i • R i := by
    apply Subtype.ext
    funext x
    rw [Submodule.coe_add,Pi.add_apply,trial_sum]
    rfl
  simp only [he,map_add B.equivFun,map_sum B.equivFun,map_smul B.equivFun]
  exact (source_cont hn hq B).add (continuousOn_finsetSum _ fun i _ =>
    (hw i).smul (continuousOn_const (c:=B.equivFun (R i))))

theorem transport (h : G.Valid A T) (hv : A.Valid T) (k : Fin d)
    (hu : t ∈ Icc 0 T) {S : Set ℝ}
    (hf : Jet S t F (-Velocity.backward (A.M t) (F t) + Dual.offset (A.q t) z)) :
    Change (A.M t) S t (fun s => G.energy A k s (F s))
      (fun x => G.rate A k t (F t) x + kick (A.p t) z (A.u t) (F t) x) := by
  have hj := Delta.moving_axis_heat_change hv.dim (A.M t) (A.q t) k
    (h.axis _ hu).hasDerivWithinAt (h.derivative _ hu).hasDerivWithinAt
    (reset_jet hf)
  rw [reset_heat hf.smooth,reset_self] at hj
  have hm := kick_all hv.dim (A:=A.M) (p':=A.p) hf
    (fun i => (hv.matrix t hu i).hasDerivWithinAt)
    (fun i => (hv.adjoint t hu i).hasDerivWithinAt)
    (hv.clock t hu).hasDerivWithinAt
  obtain ⟨g,hg,he⟩ := hm.sub (hj.scale (hasDerivWithinAt_const t S 2))
  refine ⟨g,hg,fun x => ?_⟩
  refine (he x).trans ?_
  simp only [Profile.rate,Profile.demand,heat_two]
  unfold Profile.charge Profile.diff Delta.beta
  ring

#print axioms affine_cont
#print axioms transport

end Hot
end SplitHeat
end Dual
end
end Landau.Sharp
