module
public import Sharp.Arc28Covar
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


namespace Sym

def Pos (P : Sym) := 0 < P.a ∧ 0 < P.det

def prec (P : Sym) := P.adj.times (1/P.det)

def traceCost (H B : Sym) := (B.tracePair H)^2/2-H.det*B.det

theorem det_stretch (P : Sym) (u v : ℝ) :
    (P.stretch u v).det = (u*v)^2*P.det := by
  unfold stretch det
  ring

theorem stretch_form (P : Sym) (u v s x y : ℝ) :
    (P.stretch u v).adj.form (u*(x/s)) (v*(y/s)) =
      (u*v)^2*P.adj.form x y/s^2 := by
  simp only [stretch,form,adj]
  ring

theorem det_times (P : Sym) (u : ℝ) : (P.times u).det = u^2*P.det := by
  simp only [times,det]
  ring

theorem trace_scale (P B : Sym) (u v s : ℝ) :
    ((B.stretch u v).times (1/s)).tracePair (P.stretch u v).adj =
      (u*v)^2/s*(P.adj.tracePair B) := by
  simp only [stretch,times,tracePair,adj]
  ring

theorem trace_prec (P B : Sym) : traceCost P.prec B = P.variation B/P.det^2 := by
  rw [traceCost,prec,det_times,show P.adj.det = P.det by unfold adj det; ring]
  simp only [variation,tracePair,times]
  by_cases hd : P.det = 0
  · simp [hd]
  field_simp

theorem trace_stretch (P B : Sym) (hu : u ≠ 0) (hv : v ≠ 0) (s : ℝ) :
    traceCost (P.stretch u v).prec ((B.stretch u v).times (1/s)) =
      P.variation B/(P.det^2*s^2) := by
  rw [trace_prec,variation,show ((P.stretch u v).adj.tracePair ((B.stretch u v).times (1/s))) =
    ((B.stretch u v).times (1/s)).tracePair (P.stretch u v).adj by unfold tracePair; ring,
    trace_scale,det_times,det_stretch,det_stretch,variation]
  rw [show ((u*v)^2/s*P.adj.tracePair B)^2/2-
      (u*v)^2*P.det*((1/s)^2*((u*v)^2*B.det)) =
      (u*v)^4*((P.adj.tracePair B)^2/2-P.det*B.det)/s^2 by ring,
    mul_pow (n:=2) ((u*v)^2) P.det,← pow_mul]
  rw [show (2:ℕ)*2=4 by decide, mul_div_assoc]
  rw [mul_div_mul_left _ _ (pow_ne_zero 4 (mul_ne_zero hu hv))]
  ring

theorem form_stretch (P : Sym) (hu : u ≠ 0) (hv : v ≠ 0) (s x y : ℝ) :
    (P.stretch u v).prec.form (u*(x/s)) (v*(y/s)) = P.adj.form x y/(P.det*s^2) := by
  have hc (A : Sym) (l t : ℝ) : A.prec.form l t = A.adj.form l t/A.det := by
    unfold prec times form
    ring
  rw [hc,stretch_form,det_stretch,mul_div_assoc,mul_div_mul_left _ _ (pow_ne_zero 2 (mul_ne_zero hu hv))]
  ring

theorem Pos.stretch {P : Sym} (hp : P.Pos) (hu : 0 < u) (hv : 0 < v) : (P.stretch u v).Pos := by
  refine ⟨mul_pos (mul_pos hu hu) hp.1,?_⟩
  rw [det_stretch]
  exact mul_pos (pow_pos (mul_pos hu hv) _) hp.2

end Sym

theorem shape_pos (hx : x ∈ Ioc (0:ℝ) (3/25)) (hy : y ∈ Icc (0:ℝ) (3/5))
    {w : State} (hw : bounded (rootQ x) w) :
    (shape x x y w).Pos := by
  have h := root_range hx hy
  have hp : (covariance (rootQ x) y w).Pos := ⟨(hw.diagonal h).1,h.det_pos.trans_le (hw.determinant _)⟩
  rw [shape_eq hx.2]
  exact hp.stretch (one_div_pos.mpr hx.1) (one_div_pos.mpr (Real.sqrt_pos.mpr hx.1))

#print axioms Sym.trace_stretch
#print axioms Sym.form_stretch
#print axioms shape_pos

end Arc

end
end Landau.Sharp
