module
public import Sharp.Arc28Congruence
public import Sharp.Arc28Mean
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


open AngleMix TiltMixed

variable {w : State}

theorem speed_pair (hx : x ∈ Ioc (0:ℝ) (3/25)) (hz : omega (rootQ x) ≠ 0)
    (l u : ℝ) (w : State) :
    meanSpeed x l u w 0 = 1/x*((l*f₁ (rootQ x) w + u*Real.sqrt x*g₁ (rootQ x) w)/
      (x*omega (rootQ x))) ∧
    meanSpeed x l u w 1 = 1/Real.sqrt x*((l*f₂ (rootQ x) w + u*Real.sqrt x*g₂ (rootQ x) w)/
      (x*omega (rootQ x))) := by
  have hp := hx.1
  have hs := Real.sqrt_pos.mpr hp
  simp only [meanSpeed,Pi.add_apply,Pi.smul_apply,smul_eq_mul,axialSpeed,sideSpeed,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  constructor
  · field_simp
    linarith only [congrArg (fun r => u*g₁ (rootQ x) w*r) (Real.sq_sqrt hp.le)]
  field_simp

theorem mean_second (hx : x ∈ Ioc (0:ℝ) (3/25)) (l u y : ℝ) (w : State) :
    meanAt x x l u w 1 = -l*(data (rootQ x) y w).g + u*x*(data (rootQ x) y w).q := by
  have hp := hx.1
  simp only [meanAt,Pi.add_apply,Pi.smul_apply,smul_eq_mul,lengthwise,crosswise,
    Matrix.cons_val_one,Matrix.cons_val_zero,side_at,offset,data,loss_root hx.2,rootQ_sq hx.2]
  field_simp

theorem Sym.fixed_stats (P : Sym) (hx : 0 < x) (hd : 0 < P.det) :
    let F := P.stretch (1/x) (1/Real.sqrt x)
    F.prec.a = P.ph x ∧ F.prec.c = P.pc x ∧ F.c = P.upper x := by
  have hs := Real.sqrt_pos.mpr hx
  simp only [prec,det_stretch]
  simp only [times,adj,stretch,ph,pc,upper]
  constructor
  · field_simp
  constructor <;> field_simp <;> rw [Real.sq_sqrt hx.le]
  ring

def gaussianValues (P B : Sym) (Y m : Point2) : Moments :=
  ⟨P.prec.a,P.prec.c,Y 1,P.c+(Y 1)^2,
    P.prec.form (m 0) (m 1)+P.prec.traceCost B⟩

theorem gaussian_time (hx : x ∈ Ioc (0:ℝ) (3/25)) (hy : y ∈ Icc (0:ℝ) (3/5))
    (w : State) (l b z : ℝ) :
    let A := shape x x y w
    let m := meanSpeed x l (b*z) w
    A.prec.form (m 0) (m 1) + A.prec.traceCost (shapeSpeed x y w) =
      ((data (rootQ x) y w).component x b l z).score := by
  have h := root_range hx hy
  have h₁ := (one_div_pos.mpr hx.1).ne'
  have h₂ := (one_div_pos.mpr (Real.sqrt_pos.mpr hx.1)).ne'
  obtain ⟨ha,hb⟩ := speed_pair hx h.speed.ne' l (b*z) w
  dsimp only
  rw [ha,hb,shape_eq hx.2,shapeSpeed,Sym.form_stretch _ h₁ h₂,Sym.trace_stretch _ _ h₁ h₂,
    Sym.expand]
  simp only [Angular.component,data,loss_root hx.2,mul_pow,Real.sq_sqrt hx.1.le]
  ring

theorem gaussian_match (hx : x ∈ Ioc (0:ℝ) (3/25)) (hy : y ∈ Icc (0:ℝ) (3/5))
    (hw : bounded (rootQ x) w) (l b z : ℝ) :
    gaussianValues (shape x x y w) (shapeSpeed x y w) (meanAt x x l (b*z) w)
      (meanSpeed x l (b*z) w) = (data (rootQ x) y w).component x b l z := by
  have h := root_range hx hy
  have hk := Sym.fixed_stats _ hx.1 (h.det_pos.trans_le (hw.determinant y))
  have ht := gaussian_time hx hy w l b z
  have hm := mean_second hx l (b*z) y w
  dsimp only at hk ht
  rw [shape_eq hx.2] at ht ⊢
  unfold gaussianValues
  rw [ht,hk.1,hk.2.1,hk.2.2,hm,show b*z*x=b*x*z by ring]
  simp only [data,Angular.component,loss_root hx.2]

#print axioms gaussian_time
#print axioms gaussian_match

end Arc

end
end Landau.Sharp
