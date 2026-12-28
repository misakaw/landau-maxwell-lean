module
public import Sharp.Arc28EnsembleBV
public import Sharp.Arc28Trace
public import Sharp.MovingStrong28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Arc

open Landau.Dynamics Landau.Velocity.Atom

variable {p q x y l u v z c : ℝ}


open AngleMix

variable {N : ℕ}

theorem finite_second (hx : x ∈ Ioc (0:ℝ) (3/25)) (hy : y ∈ Icc (0:ℝ) (3/5))
    (hn : 0 < N) (Y : Point2) :
    Mean volume ((1-x)*r2 Y+2*x) (fun X => physicalDensity N y x Y X * r2 X) := by
  have hp := physical_proper hx hy hn
  have hw (i : Fin (count N)) :
      Mean volume ((1-x)*r2 Y+2*x)
        (fun X => (physicalP N y x i).normal (physicalY N x Y i) X*r2 X) := by
    apply ((hp.pos i).trace_mean (physicalY N x Y i)).change_value
    rw [physical_radius hx hy hn]
    simp only [physicalP,spread,mat]
    ring
  have hh := Mean.univ fun i => (hw i).scale (weight N i)
  refine (hh.change_value (by rw [← Finset.sum_mul,weight_sum,one_mul])).congr ?_
  intro X
  simp only [physicalDensity,ensemble,Finset.sum_mul,mul_assoc]

def physicalMeasure (N : ℕ) (y x : ℝ) (Y : Point2) := densityMeasure (physicalDensity N y x Y)

theorem finite_weight (hx : x ∈ Ioc (0:ℝ) (3/25)) (hy : y ∈ Icc (0:ℝ) (3/5))
    (hn : 0 < N) (Y : Point2) :
    Mean (physicalMeasure N y x Y) (1+((1-x)*r2 Y+2*x)) Walk.weight := by
  have hd := (physical_bv hx hy hn Y).toDensity
  have hu : Mean volume 1 (physicalDensity N y x Y) :=
    ⟨hd.integrable,(physical_proper hx hy hn).integral _⟩
  have ht : Mean volume (1+((1-x)*r2 Y+2*x))
      (fun X => physicalDensity N y x Y X*Walk.weight X) :=
    (hu.add (finite_second hx hy hn Y)).congr (fun X => by rw [Walk.weight,mul_add,mul_one])
  exact ⟨hd.integrable_iff.mpr ht.integrable,(hd.integral_formula Walk.weight).trans ht.value⟩

theorem entropy_of_weak {ρ : Measure Point2} [IsProbabilityMeasure ρ]
    (hx : x ∈ Ioc (0:ℝ) (3/25)) (hy : y ∈ Icc (0:ℝ) (3/5)) (Y : Point2)
    (ht : ∀ φ : Point2 → ℝ, Continuous φ → HasCompactSupport φ →
      Tendsto (fun n => pairing (physicalMeasure (n+1) y x Y) φ) atTop (𝓝 (pairing ρ φ))) :
    Density (canonicalDensity ρ) ∧ ρ = densityMeasure (canonicalDensity ρ) ∧
      Integrable (entropyIntegrand (canonicalDensity ρ)) ∧
      Tendsto (fun n : ℕ => physicalEntropy (n+1) y x Y) atTop (𝓝 (Moving.H ρ)) := by
  have hb (n : ℕ) := physical_bv hx hy (Nat.succ_pos n) Y
  have hm (n : ℕ) := finite_weight hx hy (Nat.succ_pos n) Y
  have hh := Moving.strong_H (F:=fun n => physicalDensity (n+1) y x Y)
    (C:=variationCap x y) (M:=1+((1-x)*r2 Y+2*x)) le_rfl ht
    (Eventually.of_forall fun n => ⟨rfl,hb n⟩)
    (Eventually.of_forall fun n => ⟨(hm n).integrable,(hm n).value.le⟩)
  exact ⟨hh.1,hh.2.1,hh.2.2.1,hh.2.2.2.congr' (Eventually.of_forall fun n =>
    Moving.H_eq (hb n).toDensity rfl)⟩

#print axioms finite_weight
#print axioms entropy_of_weak

end Arc

end
end Landau.Sharp
