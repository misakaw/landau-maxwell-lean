module
public import Sharp.TriMoment28Rule
public import Sharp.TriMoment28Mesh
public import Sharp.Arc28Speed
@[expose] public section
namespace Landau.Sharp.TriMoment
noncomputable section
open Digits.Uni
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

open Set Filter Topology
variable {h q c : ℝ} {ι : Type}

namespace Rotation

open Arc (Speed clock clockDen lost den_pos)
variable {x z : ℝ} {Q H : ℝ → ℝ} {N : ℕ}

def signSine (b : Bool) (h : ℝ) := if b then sine h else -sine h

structure Grid (x z : ℝ) (Q : ℝ → ℝ) : Prop where
  band : Q x ∈ Ico (1/2:ℝ) 1
  motion : Speed x z Q (-Q x*(1-Q x))

namespace Grid

theorem domain (g : Grid x z Q) : Q x ∈ Icc (1/2:ℝ) 1 := ⟨g.band.1,g.band.2.le⟩

theorem den (g : Grid x z Q) (N i : ℕ) :
    Speed x z (fun r => clockDen (Q r) N i)
      (((i:ℝ)-N)*Q x*(1-Q x)) :=
  ((g.motion.scale N).add (((Speed.const 1).sub g.motion).scale i)).change (by ring)

theorem node (g : Grid x z Q) (hn : 0 < N) (i : ℕ) :
    Speed x z (fun r => clock (Q r) N i)
      (-clock (Q x) N i*(1-clock (Q x) N i)) := by
  have hp := den_pos g.domain hn i
  apply ((g.motion.scale N).div (g.den N i) hp.ne').change
  unfold clock
  field_simp
  unfold clockDen
  ring

theorem gap (g : Grid x z Q) (hn : 0 < N) (i : ℕ) :
    Speed x z (fun r => lost (Q r) N i)
      (clock (Q x) N i*(1-lost (Q x) N i)*lost (Q x) N i) := by
  have hp := den_pos g.domain hn (i+1)
  apply (((Speed.const 1).sub g.motion).div (g.den N (i+1)) hp.ne').change
  rw [← Arc.clock_step g.domain hn]
  unfold clock lost
  field_simp
  unfold clockDen
  ring

theorem gap_pos (g : Grid x z Q) (hn : 0 < N) (i : ℕ) :
    0 < lost (Q x) N i := div_pos (sub_pos.mpr g.band.2) (den_pos g.domain hn (i+1))

end Grid

theorem speed_rho (hh : Speed x z H (q*(1-H x)*H x)) :
    Speed x z (fun r => rho (H r)) (-2*q*H x*rho (H x)) := by
  apply (((Speed.const 1).sub hh).pow 2).change
  unfold rho
  norm_num
  ring

theorem squared_sine (h : ℝ) : h*factor h = 1-rho h^2 := by
  unfold rho factor
  ring

theorem speed_sine (hh : Speed x z H (q*(1-H x)*H x)) (hp : 0 < H x) (hl : H x ≤ 1) :
    Speed x z (fun r => sine (H r)) (speed q (H x)*sine (H x)) := by
  have hf := factor_pos hl
  have ht := mul_pos hp hf
  have h₁ : 0 < 1-rho (H x)^2 := (squared_sine (H x)) ▸ ht
  have hs := Real.sqrt_pos.mpr ht
  have hsq := ((Speed.const 1).sub ((speed_rho hh).pow 2)).sqrt h₁.ne'
  have hnew : (fun r => sine (H r)) = fun r => Real.sqrt (1-rho (H r)^2) :=
    funext (fun r => congrArg Real.sqrt (squared_sine _))
  rw [hnew]
  apply hsq.change
  rw [← squared_sine]
  unfold speed sine
  rw [div_eq_iff (by positivity : 2*Real.sqrt (H x*factor (H x)) ≠ 0)]
  rw [mul_assoc _ (Real.sqrt _) (2*Real.sqrt _),mul_left_comm (Real.sqrt _) 2,← sq,Real.sq_sqrt ht.le]
  norm_num
  field_simp

theorem speed_sign (b : Bool) (hh : Speed x z H (q*(1-H x)*H x))
    (hp : 0 < H x) (hl : H x ≤ 1) :
    Speed x z (fun r => signSine b (H r)) (speed q (H x)*signSine b (H x)) := by
  have hs := speed_sine hh hp hl
  cases b
  · exact hs.neg.change (by simp [signSine])
  exact hs

theorem Grid.turn (g : Grid x z Q) (hn : 0 < N) (i : ℕ) (b : Bool) :
    Speed x z (fun r => signSine b (lost (Q r) N i))
      (speed (clock (Q x) N i) (lost (Q x) N i)*signSine b (lost (Q x) N i)) :=
  speed_sign b (g.gap hn i) (g.gap_pos hn i) (lost_le g.domain hn i).2

end Rotation

#print axioms Rotation.Grid.node
#print axioms Rotation.Grid.turn

end
end Landau.Sharp.TriMoment
