module
public import Sharp.Draw29Chain
public import Sharp.Soft29Bound
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Draw
variable {d : ℕ}

open Landau.Sharp.Dual Dual.SplitHeat Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open Landau.Velocity.Walk
open March (Grid)
open Flex (Mat)
open BeamModel (beta)
open Loom (Row Table Slots atWord applyTo)
open Recursion (Linear basis)
open scoped Matrix BigOperators
variable {k i j : Fin d} {n N : ℕ} {r l b h θ : ℝ}
    {x u z : Space d}
open Increment (State Slot pack view update field drivers number expand)
open Quadrature (law Node weight)
open ProbabilityTheory
open scoped NNReal
variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ mΩ} {B : Axis d → ℝ → Ω → ℝ} {s t : ℝ} {Y : Ω → State d}
open Increment (Test linear_state linear_noise actual)
open Loom (power)
variable {A C : Slots (Slot d) n} {g : Grid 1}
open Moment (monomial monomial_append)
open Increment (project)
variable {H : ℕ → Grid 1} {X : ℕ → Ω → State d} {p q : State d → ℝ}

def terminal (k : Fin d) (b l : ℝ) (z x : Space d) (B : Axis d → ℝ → Ω → ℝ)
    (H : ℕ → Grid 1) (j : ℕ) := chain k b l z x B (H j) (H j).size

def Approaches (P : Measure Ω) (X : ℕ → Ω → State d) (Y : Ω → State d) : Prop :=
  ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop → ∃ ψ : ℕ → ℕ, Tendsto ψ atTop atTop ∧
    ∀ᵐ w ∂P, Tendsto (fun j => X (φ (ψ j)) w) atTop (𝓝 (Y w))

def Reads (P : Measure Ω) (X : ℕ → Ω → State d) (Y : Ω → State d) (p : State d → ℝ) : Prop :=
  Integrable (fun w => p (Y w)) P ∧
    Tendsto (fun j => ∫ w, p (X j w) ∂P) atTop (𝓝 (∫ w, p (Y w) ∂P))

variable [IsProbabilityMeasure P]

theorem Approaches.reads (h : Approaches P X Y) (hm : ∀ j, KnownMoments P (X j))
    (hp : Test p) {C : ℝ} (hb : ∀ᶠ j in atTop, (∫ w, p (X j w)^2 ∂P) ≤ C) :
    Reads P X Y p := by
  have hs (j : ℕ) : Integrable (fun w => p (X j w)^2) P := by
    simpa only [sq] using (hm j).test (hp.mul hp)
  have hd (φ : ℕ → ℕ) (hu : Tendsto φ atTop atTop) :
      ∃ ψ : ℕ → ℕ, Integrable (fun w => p (Y w)) P ∧
        Tendsto (fun j => ∫ w, p (X (φ (ψ j)) w) ∂P) atTop (𝓝 (∫ w, p (Y w) ∂P)) := by
    obtain ⟨ψ,hψ,hl⟩ := h φ hu
    refine ⟨ψ,Soft.integral_limit (f:=fun j w => p (X (φ (ψ j)) w))
      (fun _ => (hm _).test hp) (fun _ => hs _) ((hu.comp hψ).eventually hb) ?_⟩
    filter_upwards [hl] with w hw
    exact (hp.cont.tendsto _).comp hw
  exact ⟨(hd id tendsto_id).choose_spec.1,tendsto_of_subseq_tendsto fun φ hu =>
    ⟨_,(hd φ hu).choose_spec.2⟩⟩

theorem read_word (hd : 2 ≤ d) (hB : StandardDrivers P F B)
    (hg : March.Fine H) (ht : Approaches P (terminal k b l z x B H) Y)
    (A : Slots (Slot d) n) : Reads P (terminal k b l z x B H) Y (monomial A) := by
  obtain ⟨C,hC⟩ := Increment.bounded (Increment.balanced_actual hd k (n+n)) hg
    (Y₁:=fun m => run P k b l z x B (H m)) (fun m => runs hB _ k b l z x (H m))
  refine ht.reads (fun j => (data hB k b l z x (g:=H j) le_rfl).2) (Test.word A) (C:=C) ?_
  filter_upwards [hC] with m hm
  simp only [sq,monomial_append]
  have hx := (norm_le_pi_norm (project (n+n) (run P k b l z x B (H m)) (H m).size)
    (Fin.append A A)).trans (hm _ le_rfl)
  exact (le_abs_self _).trans hx

theorem read_test (hd : 2 ≤ d) (hB : StandardDrivers P F B)
    (hg : March.Fine H) (ht : Approaches P (terminal k b l z x B H) Y)
    (hp : Test p) : Reads P (terminal k b l z x B H) Y p := by
  have hm (j) := (data hB k b l z x (g:=H j) le_rfl).2
  induction hp with
  | word a => exact read_word hd hB hg ht a
  | plus hp hq hi hj =>
    refine ⟨hi.1.add hj.1,?_⟩
    simp only [integral_add hi.1 hj.1,terminal,integral_add ((hm _).test hp) ((hm _).test hq)]
    exact hi.2.add hj.2
  | left c _ hi =>
    refine ⟨hi.1.const_mul c,?_⟩
    simp only [integral_const_mul]
    exact hi.2.const_mul c

#print axioms read_word
#print axioms read_test

end Draw
end
end Landau.Sharp
