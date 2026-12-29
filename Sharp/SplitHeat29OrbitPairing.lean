module
public import Sharp.SplitHeat29End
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

open scoped RealInnerProductSpace
variable {u : Scalar d}

def sidePair (u f : Scalar d) (i j : Fin d) :=
  ∫ x, rot i j f x * (-rot i j u x) ∂law u

def sideForm (k : Fin d) (u f : Scalar d) :=
  (1/order d)*∑ i, ∑ j, missing k i j * sidePair u f i j

def spinInfo (k : Fin d) (u : Scalar d) :=
  (1/order d)*∑ i, ∑ j, missing k i j * (∫ x, (rot i j u x)^2 ∂law u)

def sideEval (k : Fin d) (hu : TagFields u) (U : Bundle (law u)) :=
  (1/order d)*∑ i, ∑ j, missing k i j *
    ⟪U (.inr (i,j)), (hu.mem (MeasurePreserving.id _) (.inr (i,j))).toLp _⟫

theorem side_cont (k : Fin d) (hu : TagFields u) : Continuous (sideEval k hu) := by
  have hc (c : Channel d) : Continuous (fun U : Bundle (law u) => U c) :=
    PiLp.continuous_apply _ _ c
  exact continuous_const.mul (continuous_finsetSum _ fun i _ =>
    continuous_finsetSum _ fun j _ => continuous_const.mul
      ((hc (.inr (i,j))).inner continuous_const))

theorem side_strip (k : Fin d) (hu : TagFields u)
    (hm : ∀ c, MemLp (X c f) 2 (law u)) :
    sideEval k hu (strip hm) = sideForm k u f := by
  unfold sideEval sideForm
  refine congrArg ((1/order d)*·) (Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => congrArg (missing k i j * ·) ?_)
  exact (mean_inner (hm (.inr (i,j))) (hu.mem (MeasurePreserving.id _) (.inr (i,j)))).value.symm

theorem side_poly [IsProbabilityMeasure (law u)] (ht : Tails (law u)) (hu : TagFields u)
    (k : Fin d) (hf : Poly n f) :
    Mean (law u) (sideForm k u f) (fun x =>
      (1/order d)*∑ i, ∑ j, missing k i j * rot i j (rot i j f) x) := by
  have he (i j : Fin d) : Mean (law u) (sidePair u f i j) (rot i j (rot i j f)) := by
    have hi := ht.lp (hf.spin i j)
    have hj := ht.poly ((hf.spin i j).spin i j)
    exact ⟨hj,(hu.test (MeasurePreserving.id _) (.inr (i,j)) (hf.spin i j).smooth hi hj).value.symm⟩
  exact (Mean.univ (fun i => Mean.univ (fun j => (he i j).scale (missing k i j)))).scale _

#print axioms side_strip
#print axioms side_poly

end Orbit

end SplitHeat
end Dual
end
end Landau.Sharp
