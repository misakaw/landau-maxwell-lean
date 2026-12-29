module
public import Sharp.TriEntropy28Linear
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped Matrix ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 4096

namespace TriEntropy
open TriBayes TriGauss AngleMix

variable {n : ℕ} {w : Fin n → ℝ}

variable {C : Fin n → TriGauss.Mat}

def hotOnly (V : Fin n → Point3) : Fin n → Point3 := fun i => ![V i 0, 0, 0]
def coldOnly (V : Fin n → Point3) : Fin n → Point3 := fun i => ![0, V i 1, V i 2]
def liftHot (H : Fin n → ℝ) : Fin n → Point3 := fun i => ![H i, 0, 0]

theorem split_velocity (V : Fin n → Point3) : hotOnly V + coldOnly V = V := by
  funext i j
  fin_cases j <;> simp [hotOnly,coldOnly]

theorem hot_move (V : Fin n → Point3) (v : Point3) (hv : v 0 = 0) :
    hotOnly (fun i => V i - v) = hotOnly V := by
  funext i
  simp [hotOnly,hv]

theorem cold_move (V : Fin n → Point3) (hv : ∀ i, V i 0 = 0) :
    coldOnly V = V := by
  funext i j
  fin_cases j <;> simp [coldOnly,hv]

theorem cold_sub (V W : Fin n → Point3) :
    coldOnly (V-W) = coldOnly V - coldOnly W := by
  funext i j
  fin_cases j <;> simp [coldOnly]

theorem Proper.action_split (h : Proper w C) (Y V : Fin n → Point3) :
    action w C Y V = action w C Y (hotOnly V) + action w C Y (coldOnly V) := by
  rw [← h.action_add,split_velocity]

theorem Proper.action_center (h : Proper w C) (Y V : Fin n → Point3)
    (v : Point3) (hv : v 0 = 0) :
    action w C Y V = action w C Y (hotOnly V) +
      action w C Y (coldOnly (fun i => V i - v)) := by
  conv_lhs => rw [← h.action_shift Y V v,h.action_split,hot_move V v hv]

theorem Proper.action_side (h : Proper w C) (Y V W : Fin n → Point3)
    (hw : ∀ i, W i 0 = 0) :
    action w C Y V = action w C Y (hotOnly V) +
      action w C Y (coldOnly (V-W)) + action w C Y W := by
  rw [cold_sub,cold_move W hw,h.action_sub,add_assoc,sub_add_cancel]
  exact h.action_split Y V

#print axioms Proper.action_side
#print axioms Proper.action_center

end TriEntropy
end
end Landau.Sharp
