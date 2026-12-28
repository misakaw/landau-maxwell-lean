module
public import Sharp.Arc28Warp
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


open PlaneHeat

def Sym.stretch (P : Sym) (u v : ℝ) : Sym := ⟨u*u*P.a,u*v*P.b,v*v*P.c⟩
def Sym.times (P : Sym) (u : ℝ) : Sym := ⟨u*P.a,u*P.b,u*P.c⟩

def spread (x y : ℝ) (w : State) := mat x (x*y) w

def shape (a x y : ℝ) (w : State) :=
  (spread x y w).stretch (axialFactor a x) (sideFactor a x)

def shapeSpeed (x y : ℝ) (w : State) :=
  ((covVel (rootQ x) y w).stretch (1/x) (1/Real.sqrt x)).times (1/(x*omega (rootQ x)))

theorem spread_eq (hx : x ≤ 3/25) (y : ℝ) (w : State) :
    spread x y w = covariance (rootQ x) y w := by
  rw [covariance,loss_root hx]
  rfl

theorem shape_eq (hx : x ≤ 3/25) (y : ℝ) (w : State) :
    shape x x y w = (covariance (rootQ x) y w).stretch (1/x) (1/Real.sqrt x) := by
  rw [shape,spread_eq hx,axial_at,side_at]

variable {W : ℝ → State}

structure TensorDeriv (x : ℝ) (F : ℝ → Sym) (B : Sym) : Prop where
  a : HasDerivAt (fun r => (F r).a) B.a x
  b : HasDerivAt (fun r => (F r).b) B.b x
  c : HasDerivAt (fun r => (F r).c) B.c x

theorem Velocities.tensor (hw : Velocities x (omega (rootQ x)) W)
    (hx : x ∈ Ioc (0:ℝ) (3/25)) (hz : omega (rootQ x) ≠ 0) (y : ℝ) :
    TensorDeriv x (fun r => shape x r y (W r)) (shapeSpeed x y (W x)) := by
  have hp := hx.1
  have hs := Real.sqrt_pos.mpr hp
  have h₁ := axial_varies hx hz
  have h₂ := side_varies hx hz
  have ht := Speed.self (x:=x) hz
  have hc := (Speed.const 1).sub (ht.mul (Speed.const y))
  have ha := ht.sub (hc.mul hw.lr)
  have hb := hc.neg.mul hw.li
  have he := ht.add (hc.mul hw.lr)
  have hA := (h₁.mul h₁).mul ha
  have hB := (h₁.mul h₂).mul hb
  have hC := (h₂.mul h₂).mul he
  unfold Speed at hA hB hC
  constructor
  · convert! hA using 1
    simp only [shapeSpeed,covVel,Sym.times,Sym.stretch,covariance,mat,axial_at,loss_root hx.2,amp]
    field_simp
    ring
  · convert! hB using 1
    simp only [shapeSpeed,covVel,Sym.times,Sym.stretch,covariance,mat,axial_at,side_at,
      loss_root hx.2,amp]
    field_simp
    ring
  convert! hC using 1
  simp only [shapeSpeed,covVel,Sym.times,Sym.stretch,covariance,mat,side_at,loss_root hx.2,amp]
  field_simp
  ring

#print axioms Velocities.tensor

end Arc

end
end Landau.Sharp
