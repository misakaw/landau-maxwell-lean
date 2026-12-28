module
public import Sharp.Charge28Upper
public import Sharp.Charge28Final
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Dual

open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

namespace Prompt.Slide
open Delta
variable {μ₀ : Measure (Space 3)} {k i j : Fin 3} {T x δ κ : ℝ}

def axH (x δ κ : ℝ) := AH x δ+2*κ*δ*bh x
def axC (x δ κ : ℝ) := AC x δ+κ*(δ*bc x-BC x δ)
def addH (x δ κ : ℝ) := 2*κ^2*δ*bh x+2*κ*x*δ*(bc x-4*bh x)
def addC (x δ κ : ℝ) := 2*κ^2*δ*bc x+2*κ*x*δ*(2*bh x-3*bc x)

def amount (x δ κ P Q W U : ℝ) :=
  (P-4*x^2*BH x δ-(axH x δ κ-W)^2/VH x δ)/W + (W-2*heat x δ)*IH x δ +
  ((Q-2*(κ-2*x)^2*BC x δ-2*(axC x δ κ-U)^2/VC x δ)/U + (U-2*heat x δ)*IC x δ)

def invoice (μ₀ : Measure (Space 3)) (k : Fin 3) (t κ P Q : ℝ) : Space 3 :=
  fun i => axis k P (Q/2) i -
    Delta.floor μ₀ k t (Axial.timeX t) (heat (Axial.timeX t) (diffusivity μ₀ k)) κ i

def gauge (δ κ : ℝ) : Gauge := ⟨(Prompt.gauge δ).H,(Prompt.gauge δ).D,κ⟩

def bill (k : Fin 3) (δ κ A B T t : ℝ) :=
  total k δ A B T t +
    ∑ i, evolve (axis k A B) T t i *
      axis k (addH (Axial.timeX t) δ κ) (addC (Axial.timeX t) δ κ/2) i

theorem valid (δ κ T : ℝ) (μ₀ : Measure (Space 3)) (k : Fin 3) (p : Space 3) :
    (gauge δ κ).Valid (Clock.basic.scheme μ₀ k p T) T :=
  ⟨zero_heat δ,fun s _ => diff_heat δ s,(Clock.valid_basic T).positive⟩

#print axioms valid

end Prompt.Slide

end Dual

end
end Landau.Sharp
