module
public import Sharp.TriMoment28Form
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
open scoped Matrix

variable {N : ℕ}
variable {P : TensorField N} {U V W X Y Z : VectorField N}

structure Duo (U V : VectorField N) : Prop where
  first : Carries false (-1) U U
  second : Carries false 1 V V
  swap : Carries true 1 U V

theorem Duo.equal (h : Duo U V) (g : Duo X Y) (hp : Respects P) :
    moment P V Y = moment P U X := by
  simpa using (hp.symmetry h.swap g.swap).symm

theorem Duo.cancel_left (h : Duo U V) (hp : Respects P) (hz : ∀ b, Carries b 1 Z Z) :
    moment P Z U = 0 ∧ moment P Z V = 0 := by
  have ha := hp.right_zero (hz false) h.first
  exact ⟨ha,by linarith only [ha,hp.symmetry (hz true) h.swap]⟩

theorem Duo.cancel_right (h : Duo U V) (hp : Respects P) (hz : ∀ b, Carries b 1 Z Z) :
    moment P U Z = 0 ∧ moment P V Z = 0 := by
  have ha := hp.left_zero h.first (hz false)
  exact ⟨ha,by linarith only [ha,hp.symmetry h.swap (hz true)]⟩

def combine (U V : VectorField N) (p r : ℝ) := p • U + r • V

theorem Duo.polar (h : Duo U V) (g : Duo X Y) (hp : Respects P) (p r a b : ℝ) :
    moment P (combine U V p r) (combine X Y a b) =
      (p*a+r*b)*moment P U X := by
  simp only [combine,moment_add_left,moment_add_right,moment_scale,
    hp.left_zero h.first g.second,hp.right_zero h.second g.first,h.equal g hp]
  ring

theorem Duo.diagonal (h : Duo U V) (hp : Respects P) (p r : ℝ) :
    moment P (combine U V p r) (combine U V p r) =
      (p^2+r^2)*moment P U U := by
  simpa only [pow_two] using h.polar h hp p r p r

theorem Duo.cross (h : Duo U V) (g : Duo X Y) (hp : Respects P) (p r : ℝ) :
    moment P (combine U V p r) (combine X Y (-r) p) = 0 ∧
    moment P (combine X Y (-r) p) (combine U V p r) = 0 := by
  rw [h.polar g hp,g.polar h hp]
  constructor <;> ring

theorem Duo.center (h : Duo U V) (hp : Respects P) (hz : ∀ b, Carries b 1 Z Z)
    (p r : ℝ) :
    moment P Z (combine U V p r) = 0 ∧ moment P (combine U V p r) Z = 0 := by
  obtain ⟨ha,hb⟩ := h.cancel_left hp hz
  obtain ⟨hc,hd⟩ := h.cancel_right hp hz
  simp [combine,moment_add_left,moment_add_right,moment_left,moment_right,ha,hb,hc,hd]

def mixing (Z U V X Y : VectorField N) (a p r d : ℝ) :=
  a • Z + combine U V p r + d • combine X Y (-r) p

theorem Duo.mixed (h : Duo U V) (g : Duo X Y) (hp : Respects P)
    (hz : ∀ b, Carries b 1 Z Z) (a p r d : ℝ) :
    moment P (mixing Z U V X Y a p r d) (mixing Z U V X Y a p r d) =
      a^2 * moment P Z Z + (p^2+r^2) * moment P U U +
      (p^2+r^2) * d^2 * moment P X X := by
  obtain ⟨ha,hb⟩ := h.center hp hz p r
  obtain ⟨hc,hd⟩ := g.center hp hz (-r) p
  obtain ⟨he,hf⟩ := h.cross g hp p r
  simp only [mixing,moment_add_left,moment_add_right,moment_left,moment_right,
    ha,hb,hc,hd,he,hf,h.diagonal hp,g.diagonal hp]
  ring

end Rotation

#print axioms Rotation.Duo.mixed

end
end Landau.Sharp.TriMoment
