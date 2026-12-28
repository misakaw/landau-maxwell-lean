module
public import Sharp.Arc28Score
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

set_option maxRecDepth 6000
set_option maxHeartbeats 8000000

def projAx (x r U F H V K : ℝ) (M : Vector) :=
    (U^2*x)*M .k1+
    (F^2*r)*M .kaac+
    (F^2*x)*M .kaa+
    (2*F*H*r)*M .kach+
    (2*F*H*x)*M .kah+
    (2*F*K*r)*M .kadk+
    (2*F*U*r)*M .kac+
    (2*F*U*x)*M .ka+
    (2*F*V*r)*M .kabd+
    (H^2*r)*M .kchh+
    (H^2*x)*M .khh+
    (2*H*K*r)*M .kdhk+
    (2*H*U*r)*M .kch+
    (2*H*U*x)*M .kh+
    (2*H*V*r)*M .kbdh+
    (-K^2*r)*M .kckk+
    (K^2*x)*M .kkk+
    (2*K*U*r)*M .kdk+
    (-2*K*V*r)*M .kbck+
    (2*K*V*x)*M .kbk+
    (U^2*r)*M .kc+
    (2*U*V*r)*M .kbd+
    (-V^2*r)*M .kbbc+
    (V^2*x)*M .kbb

theorem valueAx (x r U F H V K : ℝ) (w : State) :
    projAx x r U F H V K (features w) =
    (⟨x-r*w .lr,-r*w .li,x+r*w .lr⟩ : Sym).adj.form
      (U+F*w .zr+H*w .dzr) (V*w .zi+K*w .dzi) := by
  simp only [projAx,features,indices,mono,Sym.adj,Sym.form]
  ring

theorem avgAx (x r U F H V K : ℝ) (P : Average) :
    P (fun w => projAx x r U F H V K (features w)) = projAx x r U F H V K P.moments := by
  simp only [projAx,P.add,P.scale]
  rfl

def projLat (x r U F H V K : ℝ) (M : Vector) :=
    (U^2*x)*M .k1+
    (-F^2*r)*M .kaac+
    (F^2*x)*M .kaa+
    (-2*F*H*r)*M .kach+
    (2*F*H*x)*M .kah+
    (2*F*K*r)*M .kadk+
    (-2*F*U*r)*M .kac+
    (2*F*U*x)*M .ka+
    (2*F*V*r)*M .kabd+
    (-H^2*r)*M .kchh+
    (H^2*x)*M .khh+
    (2*H*K*r)*M .kdhk+
    (-2*H*U*r)*M .kch+
    (2*H*U*x)*M .kh+
    (2*H*V*r)*M .kbdh+
    (K^2*r)*M .kckk+
    (K^2*x)*M .kkk+
    (2*K*U*r)*M .kdk+
    (2*K*V*r)*M .kbck+
    (2*K*V*x)*M .kbk+
    (-U^2*r)*M .kc+
    (2*U*V*r)*M .kbd+
    (V^2*r)*M .kbbc+
    (V^2*x)*M .kbb

theorem valueLat (x r U F H V K : ℝ) (w : State) :
    projLat x r U F H V K (features w) =
    (⟨x-r*w .lr,-r*w .li,x+r*w .lr⟩ : Sym).adj.form
      (V*w .zi+K*w .dzi) (U+F*w .zr+H*w .dzr) := by
  simp only [projLat,features,indices,mono,Sym.adj,Sym.form]
  ring

theorem avgLat (x r U F H V K : ℝ) (P : Average) :
    P (fun w => projLat x r U F H V K (features w)) = projLat x r U F H V K P.moments := by
  simp only [projLat,P.add,P.scale]
  rfl

def projCov (x r X0 X1 X2 Y1 Y2 Z0 Z1 Z2 : ℝ) (M : Vector) :=
    (1/2*X0^2*x^2+1/2*Z0^2*x^2)*M .k1+
    (1/2*X0^2*r^2+2*X0*X1*r*x+1/2*X1^2*x^2+1/2*Z0^2*r^2-2*Z0*Z1*r*x+1/2*Z1^2*x^2)*M .kcc+
    (X0^2*r*x+X0*X1*x^2-Z0^2*r*x+Z0*Z1*x^2)*M .kc+
    (X0*X1*r^2+X1^2*r*x+Z0*Z1*r^2-Z1^2*r*x)*M .kccc+
    (X0*X2*r^2+2*X1*X2*r*x+Z0*Z2*r^2-2*Z1*Z2*r*x)*M .kccm+
    (2*X0*X2*r*x+X1*X2*x^2-2*Z0*Z2*r*x+Z1*Z2*x^2)*M .kcm+
    (X0*X2*x^2+Z0*Z2*x^2)*M .km+
    (2*X0*Y1*r^2+X0*Z1*r^2+2*X1*Y1*r*x+X1*Z0*r^2-2*Y1*Z0*r^2+2*Y1*Z1*r*x)*M .kcdd+
    (2*X0*Y1*r*x+X0*Z0*r^2+Y1^2*x^2+2*Y1*Z0*r*x)*M .kdd+
    (2*X0*Y2*r^2+2*X1*Y2*r*x-2*Y2*Z0*r^2+2*Y2*Z1*r*x)*M .kcdn+
    (2*X0*Y2*r*x+2*Y1*Y2*x^2+2*Y2*Z0*r*x)*M .kdn+
    (X0*Z2*r^2+2*X2*Y1*r*x+X2*Z0*r^2+2*Y1*Z2*r*x)*M .kddm+
    (1/2*X1^2*r^2+1/2*Z1^2*r^2)*M .kcccc+
    (X1*X2*r^2+Z1*Z2*r^2)*M .kcccm+
    (2*X1*Y1*r^2+X1*Z1*r^2-Y1^2*r^2-2*Y1*Z1*r^2)*M .kccdd+
    (2*X1*Y2*r^2-2*Y1*Y2*r^2-2*Y2*Z1*r^2)*M .kccdn+
    (X1*Z2*r^2+2*X2*Y1*r^2+X2*Z1*r^2-2*Y1*Z2*r^2)*M .kcddm+
    (1/2*X2^2*r^2+1/2*Z2^2*r^2)*M .kccmm+
    (X2^2*r*x-Z2^2*r*x)*M .kcmm+
    (1/2*X2^2*x^2+1/2*Z2^2*x^2)*M .kmm+
    (2*X2*Y2*r^2-2*Y2*Z2*r^2)*M .kcdmn+
    (2*X2*Y2*r*x+2*Y2*Z2*r*x)*M .kdmn+
    (X2*Z2*r^2)*M .kddmm+
    (Y1^2*r^2)*M .kdddd+
    (2*Y1*Y2*r^2)*M .kdddn+
    (-Y2^2*r^2)*M .kccnn+
    (Y2^2*r^2)*M .kddnn+
    (Y2^2*x^2)*M .knn

theorem valueCov (x r X0 X1 X2 Y1 Y2 Z0 Z1 Z2 : ℝ) (w : State) :
    projCov x r X0 X1 X2 Y1 Y2 Z0 Z1 Z2 (features w) =
    (⟨x-r*w .lr,-r*w .li,x+r*w .lr⟩ : Sym).variation
      ⟨X0+X1*w .lr+X2*w .dlr,Y1*w .li+Y2*w .dli,Z0+Z1*w .lr+Z2*w .dlr⟩ := by
  simp only [projCov,features,indices,mono,Sym.adj,Sym.variation,Sym.tracePair,Sym.det]
  ring

theorem avgCov (x r X0 X1 X2 Y1 Y2 Z0 Z1 Z2 : ℝ) (P : Average) :
    P (fun w => projCov x r X0 X1 X2 Y1 Y2 Z0 Z1 Z2 (features w)) = projCov x r X0 X1 X2 Y1 Y2 Z0 Z1 Z2 P.moments := by
  simp only [projCov,P.add,P.scale]
  rfl

#print axioms valueCov
#print axioms avgCov

end Arc

end
end Landau.Sharp
