module
public import Sharp.ShiftFrame28
public import Landau.Similarity
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Align

open Landau.Dynamics Landau.Velocity.Atom

variable {P : Space d ≃L[ℝ] Space d} {j : Fin d} {x y w : Space d} {c z u v : ℝ}

def Orthogonal (P : Space d ≃L[ℝ] Space d) : Prop :=
  ∀ x y, vdot (P x) (P y) = vdot x y

namespace Orthogonal

theorem norm (hp : Orthogonal P) (x : Space d) : r2 (P x) = r2 x := by
  rw [← vdot_self,hp,vdot_self]

theorem inverse (hp : Orthogonal P) : Orthogonal P.symm := by
  intro x y
  rw [← hp (P.symm x) (P.symm y),P.apply_symm_apply,P.apply_symm_apply]

theorem prod {Q : Space d ≃L[ℝ] Space d} (hp : Orthogonal P) (hq : Orthogonal Q) :
    Orthogonal (P.trans Q) := fun x y => (hq (P x) (P y)).trans (hp x y)

def sim (hp : Orthogonal P) : Similarity d where
  L := P
  offset := 0
  factor := 1
  pos := zero_lt_one
  dot := fun x y => (hp x y).trans (one_mul _).symm

theorem rows (hp : Orthogonal P) (i k : Fin d) :
    (∑ l, P (e l) i * P (e l) k) = if i = k then 1 else 0 :=
  hp.sim.rows i k

theorem coord (hp : Orthogonal P) (i : Fin d) (x : Space d) :
    (∑ l, P (e l) i * x l) = P x i :=
  hp.sim.coord i x

theorem unit_volume (hp : Orthogonal P) :
    MeasurePreserving P volume volume := by
  have hm : Measurable P := P.continuous.measurable
  have he : Measure.map P volume = ENNReal.ofReal hp.sim.jac • volume := by
    have he' : hp.sim.act = P := by funext x; simp [Similarity.act,sim]
    rw [← hp.sim.volume_map,he']
  have hj : hp.sim.jac = 1 := by
    have hi := integral_map (μ := volume) hm.aemeasurable
      (smooth_gauss 1).continuous.aestronglyMeasurable
    rw [he,integral_smul_measure,integral_gauss d zero_lt_one,smul_eq_mul,
      ENNReal.toReal_ofReal hp.sim.jac_pos.le,mul_one] at hi
    refine hi.trans ?_
    have hk (x : Space d) : gauss 1 (P x) = gauss 1 x := by rw [gauss,hp.norm,gauss]
    simp_rw [hk]
    exact integral_gauss d zero_lt_one
  exact ⟨hm,by rw [he,hj,ENNReal.ofReal_one,one_smul]⟩

end Orthogonal

#print axioms Orthogonal.unit_volume

end Align

end
end Landau.Sharp
