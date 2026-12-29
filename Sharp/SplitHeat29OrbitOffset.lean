module
public import Sharp.SplitHeat29OrbitPairing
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

variable {u : Scalar d} {m₀ : Space d}

theorem rot_offset (hij : i ≠ j) (q z : Space d) (x : Space d) :
    rot i j (rot i j (offset q z)) x =
      (q j-q i)*((x i)^2-(x j)^2) - z i*x i - z j*x j := by
  have hf := (offset_poly q z).smooth
  change x i*D j (rot i j (offset q z)) x - x j*D i (rot i j (offset q z)) x = _
  rw [D_rot _ _ _ _ hf,D_rot _ _ _ _ hf]
  simp only [rot,offset_DD,ite_true,ite_eq_right hij,ite_eq_right (Ne.symm hij)]
  simp only [offset_D]
  ring

theorem side_offset [IsProbabilityMeasure (law u)] (ht : Tails (law u)) (hu : TagFields u)
    (hij : i ≠ j) (q b : Space d) (hm : ∀ i, firstMoment (law u) i = m₀ i) :
    sidePair u (offset q (fun l => b l*m₀ l)) i j =
      (q j-q i)*(Velocity.diagonal (law u) i-Velocity.diagonal (law u) j) -
       b i*(m₀ i)^2 - b j*(m₀ j)^2 := by
  let z := fun l => b l*m₀ l
  have hf := (offset_poly q z).spin i j
  have hi := ht.lp hf
  have hj := ht.poly (hf.spin i j)
  have he := hu.test (MeasurePreserving.id _) (.inr (i,j)) hf.smooth hi hj
  have hx := ((hu.second.mean_second i).sub (hu.second.mean_second j)).scale (q j-q i)
  have hc := (hx.sub ((hu.second.mean_coord i).scale (z i))).sub
    ((hu.second.mean_coord j).scale (z j))
  rw [hm i,hm j] at hc
  refine (he.value.trans ?_)
  refine ((hc.change_value ?_).congr ?_).value
  · dsimp [z]
    ring
  intro x
  exact (rot_offset hij q z x).symm

#print axioms side_offset

end Orbit

end SplitHeat
end Dual
end
end Landau.Sharp
