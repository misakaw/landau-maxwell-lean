module
public import Sharp.TriPulse28Directions
public import Sharp.TriLaw28Formula
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped Matrix ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 4096

namespace TriPulse
open Landau.Velocity.Atom Landau.Dynamics

variable {h q δ η t θ : ℝ}

open TriMoment TriMoment.Rotation
open HighLaw28 (phase angularFrequency)

def half (f : Bool → ℂ) : ℂ := (f false + f true)/2

theorem half_add (f g : Bool → ℂ) :
    half (fun b => f b + g b) = half f + half g := by unfold half; ring

theorem half_mul (a : ℂ) (f : Bool → ℂ) :
    half (fun b => a * f b) = a * half f := by unfold half; ring

theorem half_const (a : ℂ) : half (fun _ => a) = a := by unfold half; ring

theorem half_norm {f : Bool → ℂ} {u : ℝ} (hn : ∀ b, ‖f b‖ ≤ u) : ‖half f‖ ≤ u := by
  rw [half,norm_div,Complex.norm_ofNat]
  have he := (norm_add_le (f false) (f true)).trans (add_le_add (hn false) (hn true))
  linarith

def ray (h : ℝ) (k p z x : V) :=
  pairedRate h (phase k x) (phase p x) (phase z x)

theorem ray_eval (hh : 0 ≤ h) (k p z x : V) :
    half (fun b => TriLaw.wave (k + h • p + signVal b (Real.sqrt h) • z) x) =
      TriLaw.wave k x + (h:ℂ)*ray h k p z x := by
  have e (b : Bool) :
      phase (k + h • p + signVal b (Real.sqrt h) • z) x =
      phase k x + h*phase p x + signVal b (Real.sqrt h)*phase z x := by
    change (k + h • p + signVal b (Real.sqrt h) • z) ⬝ᵥ x = _
    rw [add_dotProduct,add_dotProduct,smul_dotProduct,smul_dotProduct]
    rfl
  simp only [half,TriLaw.wave,e]
  simp only [signVal,Bool.false_eq_true,ite_false,ite_true,neg_mul,← sub_eq_add_neg]
  exact paired hh (phase k x) (phase p x) (phase z x)

def hotRate (j : Bool) (h : ℝ) (k x : V) := ray h k (hotP j h k) (hotZ j h k) x
def coolRate (h : ℝ) (k x : V) := ray h k (coolP h k) (coolZ h k) x

def spinRate (h : ℝ) (k x : V) :=
  half fun j => hotRate j h k x + half (fun b => coolRate h (hot j b h k) x)

theorem hot_step (hh : 0 ≤ h) (j : Bool) (k x : V) :
    half (fun b => TriLaw.wave (hot j b h k) x) =
      TriLaw.wave k x + (h:ℂ)*hotRate j h k x := by
  simp only [hot_eq hh]
  exact ray_eval hh _ _ _ _

theorem cool_step (hh : 0 ≤ h) (k x : V) :
    half (fun b => TriLaw.wave (cool b h k) x) =
      TriLaw.wave k x + (h:ℂ)*coolRate h k x := by
  simp only [cool_eq hh]
  exact ray_eval hh _ _ _ _

theorem spin_step (hh : 0 ≤ h) (k x : V) :
    (half fun j => half fun b => half fun c =>
      TriLaw.wave (cool c h (hot j b h k)) x) =
      TriLaw.wave k x + (h:ℂ)*spinRate h k x := by
  have he (j : Bool) :
      (half fun b => half fun c => TriLaw.wave (cool c h (hot j b h k)) x) =
      TriLaw.wave k x + (h:ℂ)*(hotRate j h k x + half (fun b => coolRate h (hot j b h k) x)) := by
    simp only [cool_step hh]
    rw [half_add,hot_step hh,half_mul,mul_add,add_assoc]
  simp only [he]
  rw [half_add,half_const,half_mul]
  rfl

#print axioms spin_step

end TriPulse
end
end Landau.Sharp
