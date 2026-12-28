module
public import Sharp.AlignSample28
public import Sharp.AlignInitial28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Align

open Landau.Dynamics Landau.Velocity.Atom

variable {P : Space d ≃L[ℝ] Space d} {j : Fin d} {x y w : Space d} {c z u v : ℝ}

variable [NeZero d] {K : ℝ} (E : Experiment d)

/-- Rotation coupling for arbitrary initial points, with a mean-square
bound independent of the lengths of the individual points. -/
theorem flow_bound (hp : Orthogonal P) (hd : 2 ≤ d) (hs : Standard μ)
    (ht : 0 ≤ t) (hK : 0 ≤ K) (hb : ∀ i, r2 (P (e i)-e i) ≤ K) (x y : Space d) :
    (∫ p, r2 (P (point E μ t x p)-coupled E P μ t y p) ∂E.P) ≤
      r2 (P x-y) + 2*t*d*K := by
  let A := physical_affine μ
  let B := affine (prescribed_cont μ) P
  have hX : Cylinder (fun p => evalFrame (A.readFrame t p) x) :=
    ((A.frame_cylinder t).pair (Cylinder.const x)).comp evalFrame_cont
  have hY : Cylinder (fun p => evalFrame (B.readFrame t p) y) :=
    ((B.frame_cylinder t).pair (Cylinder.const y)).comp evalFrame_cont
  have hF := ((hX.comp P.continuous).sub hY).comp (T := r2) smooth_r2.continuous
  refine (E.bound_const hF (fun _ => r2_nonneg _) ?_).2
  filter_upwards [(mesh_limit 1).eventually_le_const (by norm_num : (0:ℝ)<1/2)] with n hn
  simp only [System.Affine.frame_sample]
  refine ⟨(sample_past (prescribed_cont μ) P x y (mesh 1 n) (tick n t)).int,?_⟩
  refine (sample_bound (prescribed_cont μ) hp hd (fun _ hu => hs.prescribed_allowed hd hu)
    hb (mesh_pos zero_lt_one n).le hn x y (tick n t)).trans ?_
  gcongr
  exact tick_lower n ht

def factor (d : ℕ) (z h : ℝ) := h^2 * ((z+h/2)^2+2*d)

theorem aligned_bound (hd : 2 ≤ d) (hs : Standard μ) (hw : w j = 0)
    (hW : r2 w ≤ 1) (ht : 0 ≤ t) (ha : a ≠ 0) (z h : ℝ) :
    let P := turn j w hw (angle t a h)
    let X := point E μ t (a • e j + (Real.sqrt t*z) • w)
    let Y := coupled E P μ t (a • e j + (Real.sqrt t*(z+h)) • w)
    (∫ p, r2 (Y p-P (X p)) ∂E.P) ≤ t^2 * (factor d z h/a^2) := by
  intro P X Y
  have hh (p : Records d) : r2 (Y p-P (X p)) = r2 (P (X p)-Y p) := by
    apply Finset.sum_congr rfl
    intro i _
    simp only [Pi.sub_apply]
    ring
  simp_rw [hh]
  refine (flow_bound E (turn_orthogonal hw _) hd hs ht (by positivity)
    (turn_basis hw hW (angle t a h)) _ _).trans ?_
  refine (add_le_add (start_bound hw hW ht ha z h) le_rfl).trans_eq ?_
  rw [angle_sq ht,factor]
  ring

#print axioms aligned_bound

end Align

end
end Landau.Sharp
