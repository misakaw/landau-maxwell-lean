module
public import Sharp.MovingFrame28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Moving

open Landau.Velocity.Atom

variable {j i k : Fin d} {v w : Space d}


def axialPart (j : Fin d) (h : ℝ) (v : Space d) (i k : Fin d) (x : Space d) :=
  if k = j then x i + v i else fromAtom (frame j) (start j h v) h x i

def spin (j : Fin d) (h : ℝ) (v : Space d) (i k : Fin d) (x : Space d) :=
  axialPart j h v i k x • e k - axialPart j h v k i x • e i

def noise (j : Fin d) (h : ℝ) (v w : Space d) :
    Channel d → ℝ → Space d → Space d
  | .inl i, t, _ => (Real.sqrt (2*count d)*Real.sqrt (temperature j h w t i)) • e i
  | .inr (i,k), _, x => Real.sqrt (count d / order d) • spin j h v i k x

@[fun_prop] theorem axialPart_smooth (j : Fin d) (h : ℝ) (v : Space d) (i k : Fin d) :
    ContDiff ℝ ∞ (axialPart j h v i k) := by
  by_cases hk : k = j <;> unfold axialPart <;> simp only [hk,↓reduceIte] <;> fun_prop

variable {H : ℝ → ℝ} {V W : ℝ → Space d}

theorem drift_family (j : Fin d) (hH : Continuous H) (hV : Continuous V) :
    AffineFamily (fun p _ => scaledDrift (frame j) (start j (H p) (V p)) (H p)) := by
  constructor
  · unfold scaledDrift
    refine continuous_pi fun i => ?_
    by_cases hi : i = j <;> simp only [start,hi,↓reduceIte] <;> fun_prop
  · intro p t
    exact (scaledDrift_affine (frame j) (start j (H p) (V p))).affine (H p) t

theorem temp_cont (j i : Fin d) (hH : Continuous H) (hW : Continuous W) :
    Continuous (fun z : ℝ × Phase d => temperature j (H z.1) (W z.1) z.2.1 i) := by
  have hs := (scaledM_cont (frame j) i).comp
    ((hH.comp (continuous_fst (X := ℝ) (Y := Phase d))).prodMk
      (continuous_fst.comp continuous_snd))
  by_cases hi : i = j
  · simp only [temperature,hi,↓reduceIte]
    have hr : Continuous (fun z : ℝ × Phase d =>
        thermalFactor d (H z.1*z.2.1) * W z.1 j) := by unfold thermalFactor; fun_prop
    subst i
    exact hs.add hr
  simp only [temperature,ite_eq_right hi,thermalFactor]
  fun_prop

theorem axialPart_cont (j i k : Fin d) (hH : Continuous H) (hV : Continuous V) :
    Continuous (fun z : ℝ × Phase d => axialPart j (H z.1) (V z.1) i k z.2.2) := by
  by_cases hk : k = j
  · simp only [axialPart,ite_eq_left hk]; fun_prop
  by_cases hi : i = j <;>
    simp only [axialPart,ite_eq_right hk,fromAtom,Pi.add_apply,start,hi,↓reduceIte,stretch] <;>
      fun_prop

theorem noise_family (j : Fin d) (hH : Continuous H) (hV : Continuous V)
    (hW : Continuous W) (a : Channel d) :
    AffineFamily (fun p => noise j (H p) (V p) (W p) a) := by
  constructor
  · rcases a with i | ⟨i,k⟩
    · simp only [noise]
      exact (continuous_const.mul (temp_cont j i hH hW).sqrt).smul continuous_const
    · simp only [noise,spin]
      have h₁ := axialPart_cont j i k hH hV
      have h₂ := axialPart_cont j k i hH hV
      fun_prop
  intro p t x y c
  rcases a with i | ⟨i,k⟩
  · simp [noise]
  ext l
  simp only [noise,spin,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,axialPart,fromAtom,stretch,
    Pi.add_apply,Pi.zero_apply]
  split_ifs <;> ring

/-- A family on a fixed unit interval. The coordinates of v and w are
independent parameters. Their dependence on the horizon need only be
continuous and no derivative of these parameters occurs. -/
def system (j : Fin d) (h : ℝ) (v w : Space d) : Walk.System d where
  drift := scaledDrift (frame j) (start j h v) h
  noise := noise j h v w
  drift_smooth := by unfold scaledDrift; fun_prop
  noise_smooth := by
    intro a t
    change ContDiff ℝ ∞ (fun x => noise j h v w a t x)
    rcases a with i | ⟨i,k⟩ <;> simp only [noise,spin] <;> fun_prop
  joint := fun a => (noise_family j (continuous_const (y := h))
    (continuous_const (y := v)) (continuous_const (y := w)) a).joint.comp
      ((continuous_const (y := (0:ℝ))).prodMk continuous_id)

theorem parameter (j : Fin d) (hH : Continuous H) (hV : Continuous V) (hW : Continuous W) :
    Parametric (fun p => system j (H p) (V p) (W p)) :=
  ⟨drift_family j hH hV,noise_family j hH hV hW⟩

theorem affine (j : Fin d) (h : ℝ) (v w : Space d) : (system j h v w).Affine :=
  (parameter j (continuous_const (y := h)) (continuous_const (y := v))
    (continuous_const (y := w))).affine 0

#print axioms parameter

end Moving

end
end Landau.Sharp
