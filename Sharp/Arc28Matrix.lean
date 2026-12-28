module
public import Sharp.Arc28Step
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


structure Sym where
  a : ℝ
  b : ℝ
  c : ℝ

def Sym.det (P : Sym) := P.a*P.c-P.b^2
def Sym.form (P : Sym) (x y : ℝ) := P.a*x^2+2*P.b*x*y+P.c*y^2
def Sym.adj (P : Sym) : Sym := ⟨P.c,-P.b,P.a⟩

def mat (x δ : ℝ) (w : State) : Sym :=
  ⟨x-(1-δ)*w .lr,-(1-δ)*w .li,x+(1-δ)*w .lr⟩

def inject (q v : ℝ) := q^8*(v^2-v^8)/3

theorem first_step (q v e : ℝ) (w : State) :
    step q (1-v) e w .zr = v^2*w .zr-v*e*w .zi ∧
    step q (1-v) e w .zi = v^2*w .zi+v*e*w .zr := by
  simp only [step,Jet.eval,jets,r₁,i₁]
  constructor <;> ring

theorem second_step (q v e : ℝ) (w : State) :
    step q (1-v) e w .lr = v^2*(2*v^2-1)*w .lr-2*v^3*e*w .li+inject q v ∧
    step q (1-v) e w .li = v^2*(2*v^2-1)*w .li+2*v^3*e*w .lr := by
  simp only [step,Jet.eval,jets,r₂,i₂,source,inject]
  constructor <;> ring

theorem mat_step (q v e δ : ℝ) (w : State) (x y : ℝ) (he : e^2=1-v^2) :
    (mat (1-(q*v)^2) δ (step q (1-v) (-e) w)).form x y =
      (1-v^2-(1-δ)*inject q v)*x^2 + (1-v^2+(1-δ)*inject q v)*y^2 +
        (mat (1-q^2) δ w).form (v^2*x-v*e*y) (v^2*y+v*e*x) := by
  have hr : 2*v^2-1 = v^2-e^2 := by linarith only [he]
  simp only [Sym.form,mat,(second_step q v (-e) w).1,(second_step q v (-e) w).2,hr]
  linarith only [congrArg (fun u => (1-q^2)*v^2*(x^2+y^2)*u) he]

theorem mat_initial (δ x y : ℝ) : (mat 0 δ initial).form x y = 0 := by
  simp [mat,Sym.form,initial]

#print axioms mat_step

end Arc

end
end Landau.Sharp
