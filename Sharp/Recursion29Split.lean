module
public import Sharp.Recursion29Linear
public import Sharp.Hinge29Tangent
public import Sharp.Hinge29Differential
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Recursion
variable {d : ℕ}

open Loom (Row Table Slots atWord applyTo)
open scoped BigOperators
variable {ι α β : Type*} {f g : Row ι → ℝ}
open Matrix (vecMulVec)
open Flex (Mat)
open Hinge (Coefs diag block motion tangent deposit carry pushed)
open scoped Matrix
variable {O A B : Mat d} {k i j : Fin d} {x u : Space d}
    {F : Space d → ℝ} {w v : Coefs} {a θ : ℝ}
/-- Linear part of the rotation and the part of order time step. -/
def swing (k : Fin d) (u : Space d) (a b : ℝ) :=
  a • vecMulVec (e k) u - b • vecMulVec u (e k)

def bend (k : Fin d) (u : Space d) (a b c : ℝ) :=
  diag k a b + c • vecMulVec u u

def P (k : Fin d) (w : Coefs) (u : Space d) :=
  swing k u (w .hot) (w .width*w .cold)

def Q (k : Fin d) (w : Coefs) (u : Space d) :=
  bend k u (w .width*w .bias) (w .expand) (w .project)

def Pdot (k : Fin d) (w v : Coefs) (u : Space d) :=
  swing k u (v .hot) (v .width*w .cold + w .width*v .cold)

def Qdot (k : Fin d) (w v : Coefs) (u : Space d) :=
  bend k u (v .width*w .bias+w .width*v .bias) (v .expand) (v .project)

def delta (k : Fin d) (w : Coefs) (u : Space d) (θ : ℝ) :=
  P k w u + θ • Q k w u

def deltaDot (k : Fin d) (w v : Coefs) (u : Space d) (θ : ℝ) :=
  Pdot k w v u + θ • Qdot k w v u

def source (k : Fin d) (w : Coefs) := diag k (w .hotHeat) (w .coldHeat)
def kick (w : Coefs) (u : Space d) (a : ℝ) := (-(w .cold*a)) • u
def bias (k : Fin d) (w : Coefs) (a : ℝ) := (w .bias*a) • e k

theorem motion_split (k : Fin d) (w : Coefs) (u : Space d) (θ : ℝ) :
    motion k u w θ = 1 + θ • delta k w u θ := by
  simp only [motion,block,delta,P,Q,swing,bend,Hinge.diag_combo]
  module

theorem tangent_split (k : Fin d) (w v : Coefs) (u : Space d) (θ : ℝ) :
    tangent k u w v θ = θ • deltaDot k w v u θ := by
  simp only [tangent,block,deltaDot,Pdot,Qdot,swing,bend,Hinge.diag_combo]
  module

theorem deposit_split (k : Fin d) (w : Coefs) (θ : ℝ) :
    deposit k w θ = θ^2 • source k w := by rw [deposit,source,Hinge.scale_diag]

theorem shift_split (k : Fin d) (w : Coefs) (u : Space d) (θ a : ℝ) :
    Hinge.shift k u w θ a = θ • kick w u a + θ^2 • bias k w a := by
  unfold Hinge.shift kick bias
  module

theorem motion_apply (k : Fin d) (w : Coefs) (u x : Space d) (θ : ℝ) :
    motion k u w θ *ᵥ x = x + θ • (P k w u *ᵥ x) + θ^2 • (Q k w u *ᵥ x) := by
  simp only [motion_split,delta,Matrix.add_mulVec,Matrix.one_mulVec,Matrix.smul_mulVec]
  module

theorem tangent_apply (k : Fin d) (w v : Coefs) (u x : Space d) (θ : ℝ) :
    tangent k u w v θ *ᵥ x = θ • (Pdot k w v u *ᵥ x) + θ^2 • (Qdot k w v u *ᵥ x) := by
  simp only [tangent_split,deltaDot,Matrix.add_mulVec,Matrix.smul_mulVec]
  module

#print axioms motion_split
#print axioms tangent_split
#print axioms shift_split

end Recursion
end
end Landau.Sharp
