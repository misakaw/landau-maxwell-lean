module
public import Sharp.TiltMixed28Young
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace TiltMixed

open Landau.Dynamics Landau.Velocity.Atom

variable {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}

open AngleMix
variable {n : ℕ} {w : Fin n → ℝ} {X : Type*} {R g S : Fin n → X → ℝ} {x : X}

/-- The transverse velocity has components g and s·q. Here u and v
are their corrected time velocities. The projection c may depend on
the observation, and the shift coefficient z is fixed at each label. -/
def envelope (s l z c u v T g q P Q : ℝ) : ℝ :=
  z^2*(11/8*u^2+v^2) + l^2*(8/11*P^2+(Q-c)^2) - 2*l*z*c*v +
    (13/16+4/3*s)*l^2*T^2 + z^2*(8/13*(1/2*g^2+P^2)^2+3/16*s*(q^2+Q^2)^2)

def localScore (w : Fin n → ℝ) (R u v T g q P Q : Fin n → X → ℝ)
    (s : ℝ) (i : Fin n) (x : X) : ℝ :=
  u i x*obs w R P x+v i x*obs w R Q x +
    T i x*(noise w R g P i x+s*noise w R q Q i x)

theorem Positive.envelope_le (h : Positive w R x)
    (u v T g q P Q : Fin n → X → ℝ) (l z : ℝ) (c : X → ℝ) (hs : 0 ≤ s) :
    2*l*z*numerator w R (localScore w R u v T g q P Q s) x ≤
      numerator w R (fun i t => envelope s l z (c t) (u i t) (v i t) (T i t)
        (g i t) (q i t) (P i t) (Q i t)) x := by
  have ha := h.velocity u P z l 0 (a:=11/8) (b:=8/11) (by norm_num) (by norm_num)
  have hb := h.velocity v Q z l (c x) (a:=1) (b:=1) (by norm_num) (by norm_num)
  have hc := h.random T g P z l (a:=13/16) (b:=16/13) (k:=1/2) (d:=8/13)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hd := h.random T q Q z l (a:=4/3) (b:=3/4) (k:=1) (d:=3/16)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine le_trans (le_of_eq ?_) (le_trans
    (add_le_add (add_le_add ha hb) (add_le_add hc (mul_le_mul_of_nonneg_left hd hs)))
      (le_of_eq ?_))
  · simp only [numerator, Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold localScore
    ring
  simp only [numerator, Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold envelope square
  ring

#print axioms Positive.envelope_le

end TiltMixed

end
end Landau.Sharp
