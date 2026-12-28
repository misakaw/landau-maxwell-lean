module
public import Sharp.TriMoment28Jet
public import Mathlib.Analysis.Normed.Module.FiniteDimension
@[expose] public section
namespace Landau.Sharp.TriMoment
noncomputable section
open Digits.Uni
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

open Set Filter Topology
variable {h q c : ℝ} {ι : Type}

variable {E : Type*} [TopologicalSpace E] {e : E} {F G : E → Jet}

structure Regular (F : E → Jet) (e : E) : Prop where
  base : ContinuousAt (fun z => (F z).base) e
  drift : ContinuousAt (fun z => (F z).drift) e
  noise : ContinuousAt (fun z => (F z).noise) e

theorem Regular.mul {H : E → ℝ} (hf : Regular F e) (hg : Regular G e) (hh : ContinuousAt H e) :
    Regular (fun z => (F z).mul (H z) (G z)) e := by
  obtain ⟨ha,hb,hc⟩ := hf
  obtain ⟨hd,he',hf'⟩ := hg
  have hF : ContinuousAt (fun z => factor (H z)) e := by unfold factor;fun_prop
  constructor
  · exact ha.mul hd
  · exact (((hb.mul hd).add (ha.mul he')).add ((hh.mul hb).mul he')).add
      ((hF.mul hc).mul hf')
  exact ((ha.add (hh.mul hb)).mul hf').add (hc.mul (hd.add (hh.mul he')))

theorem regular_monomial {H : E → ℝ} {Z : E → Coord → Jet}
    (hh : ContinuousAt H e) (hz : ∀ i, Regular (fun u => Z u i) e) (I : List ℕ) :
    Regular (fun u => monomial (H u) (Z u) I) e := by
  induction I with
  | nil => exact ⟨continuousAt_const, continuousAt_const, continuousAt_const⟩
  | cons i I ih => exact (hz (ix i)).mul ih hh

abbrev Param := ℝ × (ℝ × State)

def compactSet : Set Param :=
  Icc (0:ℝ) 1 ×ˢ (Icc (0:ℝ) 1 ×ˢ Metric.closedBall (0:State) 1)

theorem compact_parameters : IsCompact compactSet :=
  isCompact_Icc.prod (isCompact_Icc.prod (isCompact_closedBall _ _))

/-- Conditions on the exact single-step rule. At zero step, the sum of
the drifts of the two planes is four times the physical drift. -/
structure Scheme where
  jet : Mode → Bool → ℝ → ℝ → ℝ → State → Coord → Jet
  base : ∀ m j q h k w i, (jet m j q h k w i).base = w i
  homogeneous : ∀ m j q h k w t i,
    jet m j q h (t*k) (t • w) i = (jet m j q h k w i).scale t
  regular : ∀ m j (z : ℝ × Param), z.1 ≤ 1 → ∀ i,
    Regular (fun v : ℝ × Param => jet m j v.2.1 v.1 v.2.2.1 v.2.2.2 i) z
  drift_pair : ∀ m q w (i : Coord),
    (jet m true q 0 1 w i).drift + (jet m false q 0 1 w i).drift = action m q (lift w) i.val
  noise_eq : ∀ m j q w (i : Coord),
    2*(jet m j q 0 1 w i).noise = noise m j q (lift w) i.val

namespace Scheme
variable (J : Scheme) (m : Mode)

def step (j : Bool) (q h e : ℝ) (w : State) : State :=
  fun i => (J.jet m j q h 1 w i).eval h e

def part (j : Bool) (I : List ℕ) (q h k : ℝ) (w : State) :=
  (monomial h (J.jet m j q h k w) I).drift

def drift (I : List ℕ) (q h k : ℝ) (w : State) :=
  (J.part m true I q h k w + J.part m false I q h k w)/2

def normalized (I : List ℕ) (v : ℝ × Param) :=
  J.drift m I v.2.1 v.1 v.2.2.1 v.2.2.2

theorem normalized_continuous (I : List ℕ) :
    ContinuousOn (J.normalized m I) (Icc 0 1 ×ˢ compactSet) := by
  intro z hz
  have p (j : Bool) := (regular_monomial (H:=Prod.fst)
    (Z:=fun v : ℝ × Param => J.jet m j v.2.1 v.1 v.2.2.1 v.2.2.2)
    continuousAt_fst (J.regular m j z hz.1.2) I).drift
  exact (((p true).add (p false)).div_const 2).continuousWithinAt

theorem drift_scale (I : List ℕ) (q h k t : ℝ) (w : State) :
    J.drift m I q h (t*k) (t • w) = t^I.length*J.drift m I q h k w := by
  have hJ (j : Bool) :
      J.jet m j q h (t*k) (t • w) = fun i => (J.jet m j q h k w i).scale t :=
    funext (J.homogeneous m j q h k w t)
  simp only [drift,part,hJ,mono_scale]
  simp only [Jet.scale]
  ring

theorem step_average (j : Bool) (w : State) (I : List ℕ) {e : ℝ} (he : e^2 = h*factor h) :
    (mono (lift (J.step m j q h e w)) I + mono (lift (J.step m j q h (-e) w)) I)/2 =
      mono (lift w) I + h*J.part m j I q h 1 w := by
  have hf := mono_average (J.jet m j q h 1 w) he I
  simp only [J.base] at hf
  exact hf

def average (j : Bool) (q h e : ℝ) (w : State) (f : State → ℝ) :=
  (f (J.step m j q h e w)+f (J.step m j q h (-e) w))/2

def branches (q h e : ℝ) (w : State) (f : State → ℝ) :=
  (J.average m true q h e w f + J.average m false q h e w f)/2

theorem branch_average (w : State) (I : List ℕ) {e : ℝ} (he : e^2 = h*factor h) :
    J.branches m q h e w (fun z => mono (lift z) I) =
      mono (lift w) I + h*J.drift m I q h 1 w := by
  rw [branches,average,average,J.step_average m true w I he,J.step_average m false w I he,
    drift]
  ring

end Scheme

#print axioms Scheme.branch_average
#print axioms Scheme.normalized_continuous

end
end Landau.Sharp.TriMoment
