module
public import Sharp.TriEntropy28Harmonic
public import Sharp.TriMoment28Stein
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

open TriMoment.Angular (Remainder)

/-- Entry bounds are independent of the number of mixture components. -/
def VecCap (B : ℝ) (v : Point3) := ∀ j, |v j| ≤ B
def MatCap (B : ℝ) (Q : TriGauss.Mat) := ∀ j k, |Q j k| ≤ B

def ObsCap (B : ℝ) (p : Point3 → Point3) :=
  (∀ j, Continuous (fun X => p X j)) ∧ ∀ X j, |p X j| ≤ B*(1+r2 X)

def angleMean (m b c : Point3) (β θ : ℝ) := m + rotateTest b c (β*θ)

def angularProbe (Q : TriGauss.Mat) (m b c H J : Point3) (p : Point3 → Point3)
    (α β θ : ℝ) :=
  probe Q (angleMean m b c β θ) (crossTest H J (α*θ)) p

def angularSlope (Q : TriGauss.Mat) (m b c H J : Point3) (p : Point3 → Point3)
    (α β θ : ℝ) :=
  β*response Q (angleMean m b c β θ) (crossTest H J (α*θ)) (crossTest b c (β*θ)) p -
    α*probe Q (angleMean m b c β θ) (rotateTest H J (α*θ)) p

/-- A uniform quadratic Taylor estimate for one conditional Gaussian.
There is no derivative of the observation function in this statement. -/
def UniformTaylor : Prop :=
  ∀ B : ℝ, 1 ≤ B → ∃ K : ℝ, 0 ≤ K ∧
    ∀ (Q : TriGauss.Mat) (m b c H J : Point3) (p : Point3 → Point3) (α β : ℝ),
      Q.PosDef → MatCap B Q → MatCap B Q⁻¹ →
      VecCap B m → VecCap B b → VecCap B c → VecCap B H → VecCap B J →
      ObsCap B p → α ∈ Icc (0:ℝ) 1 → β ∈ Icc (0:ℝ) 1 →
      Remainder K (angularProbe Q m b c H J p α β) (angularSlope Q m b c H J p α β)

#print axioms UniformTaylor

end TriEntropy
end
end Landau.Sharp
