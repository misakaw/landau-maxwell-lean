module
public import Sharp.March29Weak
public import Sharp.Lift29HotSignal
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace March
variable {d : ℕ}

open Landau.Sharp.Dual Dual.SplitHeat Landau.Dynamics Landau.Velocity.Atom Landau.Angular
variable {n : ℕ} {T t : ℝ} {ν : Curve d} {M : ℝ → Space d}
    {W : ℝ → Hot.Form d} {z : Space d} {k : Fin d}
    {f g : Space d → ℝ}

abbrev Test (d n : ℕ) := Trial d n × Trial d n

def both : Module.End ℝ (Trial d n) →ₗ[ℝ] Module.End ℝ (Test d n) where
  toFun Q := Q.prodMap Q
  map_add' Q P := by apply LinearMap.ext; intro v; rfl
  map_smul' a Q := by apply LinearMap.ext; intro v; rfl

def force (n : ℕ) (k : Fin d) (z : Space d) : Module.End ℝ (Test d n) :=
  ((4/order d : ℝ) • ((Hot.twirl n k z).comp
    (LinearMap.snd ℝ (Trial d n) (Trial d n)))).prod 0

/-- Joint generator for ordinary moments and twice the signed moments. -/
def coupled (n : ℕ) (k : Fin d) (z m : Space d) : Module.End ℝ (Test d n) :=
  both (op n m) + force n k z

theorem coupled_apply (k : Fin d) (z m : Space d) (p : Test d n) :
    coupled n k z m p =
      (op n m p.1 + (4/order d : ℝ) • Hot.twirl n k z p.2,op n m p.2) := by
  apply Prod.ext
  · rfl
  exact add_zero _

theorem coupled_regular (hM : ∀ i, ContinuousOn (fun u => M u i) (Icc 0 T))
    (k : Fin d) (z : Space d) (n : ℕ) :
    Regular T (fun t => coupled n k z (M t)) := by
  simp only [coupled,op,map_add both,map_sum both,map_smul both]
  exact .add (.add (Regular.sum (U := fun i t => M t i • both (opΔ n i))
    Finset.univ (fun i _ => .mul (hM i) _)) (.constant _)) (.constant _)

#print axioms coupled_apply
#print axioms coupled_regular

end March
end
end Landau.Sharp
