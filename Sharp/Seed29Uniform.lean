module
public import Sharp.Seed29Layer
public import Sharp.Seed29Along
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Seed
variable {d : ℕ}

open Landau.Sharp.Dual Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open March (Readout)
open Flex (Mat)
open scoped Matrix
variable {n m : ℕ} {f g : Space d → ℝ} {U : Readout d}
    {A B Q : Mat d} {Y a : Space d} {i j k : Fin d}
variable {r c t : ℝ} {V : ℝ → Readout d}

structure Box (V : ℝ → Readout d) (A : Mat d) (a : Space d) (t r : ℝ) : Prop where
  time : 0 ≤ t
  path : Path V A a t
  space : ∀ s ∈ Icc 0 t, V s ∈ bounded r
  drift : ∀ i j, |A i j| ≤ r
  heat : ∀ i, |a i| ≤ r

theorem Box.layer {S : Set (Readout d)} (h : Box V A a t r) (hu : U ∈ S) :
    derived A a U ∈ Seed.layer S r :=
  ⟨U,hu,A,a,h.drift,h.heat,rfl⟩

/-- Uniform estimates up to second order for every path in the box,
including paths issued from point masses. No lower eigenvalue bound. -/
theorem uniform (r : ℝ) (hf : Poly n f) :
    ∃ c, 0 ≤ c ∧ ∀ {V : ℝ → Readout d} {A a t}, Box V A a t r →
      |(V t).eval f-(V 0).eval f| ≤ c*t ∧
      |(V t).eval f-(V 0).eval f-t*(V 0).eval (gen A a f)| ≤ c*t^2 ∧
      |(V t).eval f-(V 0).eval f-t*(V 0).eval (gen A a f)-
        t^2/2*(V 0).eval (gen A a (gen A a f))| ≤ c*t^3 := by
  let S := bounded (d:=d) r
  have h₁ : Tame (layer S r) := Tame.layer (tame r) r
  have h₂ : Tame (layer (layer S r) r) := Tame.layer h₁ r
  have h₃ : Tame (layer (layer (layer S r) r) r) := Tame.layer h₂ r
  obtain ⟨a,ha,ha'⟩ := h₁ hf
  obtain ⟨b,hb,hb'⟩ := h₂ hf
  obtain ⟨c,hc,hc'⟩ := h₃ hf
  refine ⟨a+b+c,by positivity,?_⟩
  intro V A u t h
  refine ⟨h.path.order₀ hf h.time ?_,h.path.order₁ hf h.time (by positivity) ?_,
    h.path.order₂ hf h.time (by positivity) ?_⟩
  · exact fun s hs => (ha' _ (h.layer (h.space s hs))).trans (by linarith)
  · exact fun s hs => (hb' _ (h.layer (h.layer (h.space s hs)))).trans (by linarith)
  exact fun s hs => (hc' _ (h.layer (h.layer (h.layer (h.space s hs))))).trans (by linarith)

#print axioms uniform

end Seed
end
end Landau.Sharp
