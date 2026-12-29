module
public import Sharp.SplitHeat29RectangleWidth
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)}

namespace Dual
open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

namespace SplitHeat

namespace Arc
open Turn Two Landau.Velocity.Walk BeamModel Rectangle
variable {t s j c g a h z u k L : ℝ}
def box (s : ℝ) := 6*(1-s)*(2-s)
def bend (s : ℝ) := s^2*(6-5*s)
def curve (s : ℝ) := s+bend s/box s

theorem box_pos (hs : s < 1) : 0 < box s := by
  unfold box
  have hp : 0 < 1-s := by linarith
  have hn : 0 < 2-s := by linarith
  positivity

theorem curve_deriv (t : ℝ) :
    HasDerivAt (fun t => curve (scale t))
      (2+12*(1-scale t)*scale t^4/box (scale t)^2) t := by
  have h := Chord.scale_ode t
  have hp := box_pos (sub_pos.mp (remaining t))
  apply (h.add (((h.pow 2).mul ((h.const_mul 5).const_sub 6)).div
    ((((h.const_sub 1).const_mul 6)).mul (h.const_sub 2)) hp.ne')).congr_deriv
  simp only [Pi.mul_apply,Pi.pow_apply]
  have hu := remaining t
  have hu' : 0 < 2-scale t := by linarith only [hu]
  unfold box at *
  field_simp
  ring

theorem time_upper (ht : 0 < t) : 2*t ≤ curve (scale t) := by
  refine compare ht 0 ?_ (fun s => (hasDerivAt_id' s).const_mul 2) curve_deriv ?_
  · norm_num [curve,scale,bend]
  intro s _
  have hp := remaining s
  simp only [zero_mul,add_zero,mul_one]
  exact le_add_of_nonneg_right (by positivity)

def loc (s z : ℝ) := s*box s+bend s*z
def key (s j z : ℝ) := box s-j*loc s z

theorem choose (ht : 0 < t) (hj : j ∈ Ioc (0:ℝ) (1/3)) :
    ∃ z ∈ Icc (0:ℝ) 1, 1-decay j t = j*loc (scale t) z/box (scale t) ∧
      decay j t = key (scale t) j z/box (scale t) := by
  have hp := hj.1
  have hu := remaining t
  have hd := box_pos (sub_pos.mp hu)
  have ha := positive ht
  have hb : 0 < bend (scale t) := mul_pos (by positivity) (by linarith only [hu])
  have hl := power_small ht (j:=j) ⟨hp.le,by linarith only [hj.2]⟩
  have hw : (1-decay j t)/j ≤ scale t+bend (scale t)/box (scale t) := by
    apply le_trans _ (time_upper ht)
    apply (div_le_iff₀ hp).mpr
    unfold decay
    linarith only [Real.add_one_le_exp (-(2*j)*t)]
  let z := ((1-decay j t)/j-scale t)*box (scale t)/bend (scale t)
  have h0 : 0 ≤ (1-decay j t)/j-scale t :=
    sub_nonneg.mpr ((le_div_iff₀ hp).mpr (by linarith only [hl]))
  have h1 : z ≤ 1 := by
    apply (div_le_one hb).2
    exact (le_div_iff₀ hd).mp (sub_le_iff_le_add'.mpr hw)
  refine ⟨z,⟨div_nonneg (mul_nonneg h0 hd.le) hb.le,h1⟩,?_,?_⟩
  · unfold loc
    dsimp [z]
    field_simp
    ring
  unfold key loc
  dsimp [z]
  field_simp
  ring

#print axioms choose

end Arc

end SplitHeat
end Dual
end
end Landau.Sharp
