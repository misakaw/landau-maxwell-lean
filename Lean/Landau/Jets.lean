module

public import Landau.SmoothedPDE

@[expose] public section

/-!
# Time-dependent smooth functions

Spatial derivatives of every finite order are jointly continuous on
the chosen time set. There is no assumption on time derivatives here.
-/

namespace Landau.Velocity
open MeasureTheory Set Filter Topology
open scoped ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2700000

variable {d : ℕ} {A : Set ℝ} {U V : Path d} {n : ℕ}

def partialPath (i : Fin d) (U : Path d) : Path d := fun t => D i (U t)
noncomputable def Jet (A : Set ℝ) (n : ℕ) (U : Path d) : Prop :=
  match n with
  | 0 => (∀ t ∈ A, ContDiff ℝ ∞ (U t)) ∧
      ContinuousOn (fun z : Phase d => U z.1 z.2) (A ×ˢ univ)
  | m+1 => Jet A m U ∧ ∀ i, Jet A m (partialPath i U)

def Joint (A : Set ℝ) (U : Path d) : Prop := ∀ n, Jet A n U

theorem D_reciprocal (i : Fin d) {f : Space d → ℝ} (hf : ContDiff ℝ ∞ f)
    (hp : ∀ x, f x ≠ 0) (x : Space d) :
    D i (fun y => (f y)⁻¹) x = (-1:ℝ)*((f x)⁻¹*((f x)⁻¹*D i f x)) := by
  have h := D_mul i x (hf.inv hp) hf
  have he : (fun y => f⁻¹ y * f y) = fun _ => (1:ℝ) :=
    funext fun y => inv_mul_cancel₀ (hp y)
  rw [he,D_const] at h
  change 0 = D i (fun y => (f y)⁻¹) x * f x + (f x)⁻¹ * D i f x at h
  have h₀ := hp x
  field_simp at h ⊢
  linarith only [h]

theorem D_log (i : Fin d) {f : Space d → ℝ} (hf : ContDiff ℝ ∞ f)
    (hp : ∀ x, f x ≠ 0) (x : Space d) :
    D i (fun y => Real.log (f y)) x = (f x)⁻¹*D i f x := by
  unfold D
  rw [((hf.differentiable (by simp) x).hasFDerivAt.log (hp x)).fderiv]
  rfl

namespace Jet

theorem base (h : Jet A n U) : Jet A 0 U := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih h.1

theorem smooth (h : Jet A n U) : ∀ t ∈ A, ContDiff ℝ ∞ (U t) := h.base.1

theorem congr (h : Jet A n U) (he : ∀ t ∈ A, ∀ x, U t x = V t x) : Jet A n V := by
  induction n generalizing U V with
  | zero =>
    refine ⟨fun t ht => (funext (he t ht) : U t = V t) ▸ h.1 t ht,?_⟩
    exact h.2.congr fun p hp => (he p.1 hp.1 p.2).symm
  | succ n ih =>
    refine ⟨ih h.1 he,fun i => ih (h.2 i) ?_⟩
    intro t ht x
    unfold partialPath
    rw [show U t = V t from funext (he t ht)]

theorem fixed (A : Set ℝ) (n : ℕ) {f : Space d → ℝ} (hf : ContDiff ℝ ∞ f) :
    Jet A n (fun _ => f) := by
  induction n generalizing f with
  | zero => exact ⟨fun _ _ => hf,(hf.continuous.comp continuous_snd).continuousOn⟩
  | succ n ih => exact ⟨ih hf,fun i => ih (smooth_D i hf)⟩

theorem time (n : ℕ) {g : ℝ → ℝ} (hg : ContinuousOn g A) :
    Jet A n (fun t (_ : Space d) => g t) := by
  induction n with
  | zero =>
    exact ⟨fun _ _ => contDiff_const,hg.comp
      (continuous_fst.continuousOn (s := A ×ˢ (univ : Set (Space d)))) (fun _ hp => hp.1)⟩
  | succ n ih =>
    refine ⟨ih,fun i => (fixed A n (contDiff_const (c := (0:ℝ)) (E := Space d))).congr ?_⟩
    intro t ht x
    rw [partialPath,D_const]

theorem add (h : Jet A n U) (k : Jet A n V) :
    Jet A n (fun t x => U t x+V t x) := by
  induction n generalizing U V with
  | zero => exact ⟨fun t ht => (h.1 t ht).add (k.1 t ht),h.2.add k.2⟩
  | succ n ih =>
    refine ⟨ih h.1 k.1,fun i => (ih (h.2 i) (k.2 i)).congr ?_⟩
    exact fun t ht x => (D_add i x (h.smooth t ht) (k.smooth t ht)).symm

theorem mul (h : Jet A n U) (k : Jet A n V) :
    Jet A n (fun t x => U t x*V t x) := by
  induction n generalizing U V with
  | zero => exact ⟨fun t ht => (h.1 t ht).mul (k.1 t ht),h.2.mul k.2⟩
  | succ n ih =>
    refine ⟨ih h.1 k.1,fun i => ((ih (h.2 i) k.1).add (ih h.1 (k.2 i))).congr ?_⟩
    exact fun t ht x => (D_mul i x (h.smooth t ht) (k.smooth t ht)).symm

theorem reciprocal (h : Jet A n U) (hp : ∀ t ∈ A, ∀ x, U t x ≠ 0) :
    Jet A n (fun t x => (U t x)⁻¹) := by
  induction n generalizing U with
  | zero =>
    exact ⟨fun t ht => (h.1 t ht).inv (hp t ht),h.2.inv₀ fun z hz => hp z.1 hz.1 z.2⟩
  | succ n ih =>
    have hi := ih h.1 hp
    have h₀ := fixed A n (contDiff_const (c := (-1:ℝ)) (E := Space d))
    refine ⟨hi,fun i => (h₀.mul (hi.mul (hi.mul (h.2 i)))).congr ?_⟩
    exact fun t ht x => (D_reciprocal i (h.smooth t ht) (hp t ht) x).symm

theorem log (h : Jet A n U) (hp : ∀ t ∈ A, ∀ x, U t x ≠ 0) :
    Jet A n (fun t x => Real.log (U t x)) := by
  induction n with
  | zero =>
    exact ⟨fun t ht => (h.1 t ht).log (hp t ht),h.2.log fun z hz => hp z.1 hz.1 z.2⟩
  | succ n ih =>
    refine ⟨ih h.1,fun i => ((h.1.reciprocal hp).mul (h.2 i)).congr ?_⟩
    exact fun t ht x => (D_log i (h.smooth t ht) (hp t ht) x).symm

theorem exp (h : Jet A n U) : Jet A n (fun t x => Real.exp (U t x)) := by
  induction n with
  | zero => exact ⟨fun t ht => (h.1 t ht).exp,h.2.rexp⟩
  | succ n ih =>
    have he := ih h.1
    refine ⟨he,fun i => (he.mul (h.2 i)).congr ?_⟩
    exact fun t ht x => (D_exp i x (h.smooth t ht)).symm

end Jet

namespace Joint
theorem smooth (h : Joint A U) : ∀ t ∈ A, ContDiff ℝ ∞ (U t) := (h 0).1
theorem cont (h : Joint A U) :
    ContinuousOn (fun z : Phase d => U z.1 z.2) (A ×ˢ univ) := (h 0).2
theorem partialD (h : Joint A U) (i : Fin d) :
    Joint A (fun t => D i (U t)) := fun n => (h (n+1)).2 i
theorem fixed {f : Space d → ℝ} (hf : ContDiff ℝ ∞ f) :
    Joint A (fun _ => f) := fun n => Jet.fixed _ n hf
theorem time {g : ℝ → ℝ} (hg : ContinuousOn g A) :
    Joint A (fun t (_ : Space d) => g t) := fun n => Jet.time n hg
theorem add (h : Joint A U) (k : Joint A V) :
    Joint A (fun t x => U t x+V t x) := fun n => (h n).add (k n)
theorem mul (h : Joint A U) (k : Joint A V) :
    Joint A (fun t x => U t x*V t x) := fun n => (h n).mul (k n)
theorem log (h : Joint A U) (hp : ∀ t ∈ A, ∀ x, U t x ≠ 0) :
    Joint A (fun t x => Real.log (U t x)) := fun n => (h n).log hp
theorem exp (h : Joint A U) :
    Joint A (fun t x => Real.exp (U t x)) := fun n => (h n).exp
end Joint

end
end Landau.Velocity
