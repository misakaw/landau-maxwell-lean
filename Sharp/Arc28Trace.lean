module
public import Sharp.Arc28Gaussian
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


open AngleMix ScoreMom28

variable {N : ℕ}

theorem track_length (hq : q ∈ Icc (1/2:ℝ) 1) (hn : 0 < N)
    (i : ℕ) (σ : BoolPattern i) :
    (track q N i σ .zr)^2+(track q N i σ .zi)^2 = (clock q N i)^2 := by
  induction i with
  | zero => simp [track,initial,clock_start hq hn]
  | succ i ih =>
    let Q := clock q N i
    let h := lost q N i
    let v := 1-h
    let e := -boolSign (σ 0)*sine h
    let w := track q N i (fun j => σ j.succ)
    have he : e^2 = 1-v^2 := by
      rw [show e^2 = (sine h)^2 by
        unfold e
        rw [mul_pow,neg_sq,show boolSign (σ 0)^2=1 by cases σ 0 <;> norm_num [boolSign],one_mul],
        sine_sq (lost_le hq hn i)]
      unfold v
      ring
    have hw : (w .zr)^2+(w .zi)^2 = Q^2 := ih (fun j => σ j.succ)
    obtain ⟨ha,hb⟩ := first_step Q v e w
    rw [show 1-v=h by unfold v; ring] at ha hb
    rw [clock_step hq hn]
    change (step Q h e w .zr)^2+(step Q h e w .zi)^2 = (Q*v)^2
    rw [ha,hb]
    calc
      _ = v^2*(v^2+e^2)*((w .zr)^2+(w .zi)^2) := by ring
      _ = _ := by rw [hw,he]; ring

theorem physical_radius (hx : x ∈ Ioc (0:ℝ) (3/25)) (hy : y ∈ Icc (0:ℝ) (3/5))
    (hn : 0 < N) (Y : Point2) (i : Fin (count N)) :
    r2 (physicalY N x Y i) = (1-x)*r2 Y := by
  have h := track_length (root_range hx hy).clock_domain hn N (signsAt N i)
  rw [clock_end _ hn,rootQ_sq hx.2] at h
  change (sample N x i .zr)^2+(sample N x i .zi)^2 = 1-x at h
  rw [physicalY,← h]
  simp only [r2,Fin.sum_univ_two,rotate,Matrix.cons_val_zero,Matrix.cons_val_one]
  ring

theorem Sym.Pos.axis_second {P : Sym} (hp : P.Pos) (Y : Point2) :
    Mean volume ((Y 0)^2+P.a) (fun X => P.normal Y X*(X 0)^2) := by
  rw [← show affineGaussianDensity P.factor Y = P.normal Y from funext (hp.density_eq Y)]
  apply mean_affineGaussianDensity_transport P.factor Y (fun X => (X 0)^2)
  have h₀ := (mean_gauss 2 zero_lt_one).scale ((Y 0)^2)
  have h₁ := (mean_gauss_coord (0 : Fin 2) zero_lt_one).scale (2*Y 0*Real.sqrt P.a)
  have h₂ := (mean_gauss_pair (0 : Fin 2) 0 zero_lt_one).scale ((Real.sqrt P.a)^2)
  refine (((h₀.add h₁).add h₂).change_value (by simp [Real.sq_sqrt hp.1.le])).congr fun Z => ?_
  simp only [Pi.add_apply,hp.factor_apply,Sym.lowerMap,Matrix.cons_val_zero]
  ring

theorem Sym.Pos.trace_mean {P : Sym} (hp : P.Pos) (Y : Point2) :
    Mean volume (r2 Y + (P.a+P.c)) (fun X => P.normal Y X*r2 X) := by
  have hh := (hp.axis_second Y).add (analytic_integrals P hp Y 0 P).second
  refine (hh.change_value ?_).congr (fun X => ?_)
  · simp only [r2,Fin.sum_univ_two,gaussianValues]
    ring
  rw [r2,Fin.sum_univ_two]
  ring

#print axioms physical_radius
#print axioms Sym.Pos.trace_mean

end Arc

end
end Landau.Sharp
