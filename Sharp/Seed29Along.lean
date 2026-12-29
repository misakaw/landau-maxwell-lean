module
public import Sharp.Seed29Rep
public import Sharp.Seed29Variation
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
variable {V : ℝ → Readout d} {t c : ℝ}

/-- On an interval a Gaussian family is specified by its mean,
covariance, and Wick identities. It may start at a point mass. -/
def Path (V : ℝ → Readout d) (A : Mat d) (a : Space d) (t : ℝ) : Prop :=
  ∃ (y : ℝ → Space d) (q : ℝ → Mat d), ∀ s ∈ Icc 0 t,
    Wick (V s) (y s) (q s) ∧ Evolves y q A a s

namespace Path

theorem extend (h : Path V A a t) (hf : Poly n f) :
    ∃ F : ℝ → ℝ, ∀ s ∈ Icc 0 t,
      F s = (V s).eval f ∧ HasDerivAt F ((V s).eval (gen A a f)) s := by
  obtain ⟨y,q,hh⟩ := h
  obtain ⟨P,hP⟩ := exists_rep hf
  exact ⟨fun s => P (point (y s) (q s)),fun s hs =>
    ⟨hP.value (hh _ hs).1,hP.derivative (hh _ hs).1 (hh _ hs).2⟩⟩

theorem restrict (h : Path V A a t) {u} (hu : u ≤ t) : Path V A a u := by
  obtain ⟨y,q,hh⟩ := h
  exact ⟨y,q,fun s hs => hh _ ⟨hs.1,hs.2.trans hu⟩⟩

theorem order₀ (h : Path V A a t) (hf : Poly n f) (ht : 0 ≤ t)
    (hh : ∀ s ∈ Icc 0 t, |(V s).eval (gen A a f)| ≤ c) :
    |(V t).eval f-(V 0).eval f| ≤ c*t := by
  obtain ⟨F,hF⟩ := h.extend hf
  rw [← (hF _ (right_mem_Icc.mpr ht)).1,← (hF _ (left_mem_Icc.mpr ht)).1]
  exact variation ht (fun s hs => (hF s hs).2) hh

theorem order₁ (h : Path V A a t) (hf : Poly n f) (ht : 0 ≤ t) (hc : 0 ≤ c)
    (hh : ∀ s ∈ Icc 0 t, |(V s).eval (gen A a (gen A a f))| ≤ c) :
    |(V t).eval f-(V 0).eval f-t*(V 0).eval (gen A a f)| ≤ c*t^2 := by
  obtain ⟨F,hF⟩ := h.extend hf
  rw [← (hF _ (right_mem_Icc.mpr ht)).1,← (hF _ (left_mem_Icc.mpr ht)).1]
  exact variation₁ ht hc (fun s hs => (hF s hs).2) fun s hs =>
    (h.restrict hs.2).order₀ (gen_poly A a hf) hs.1 (fun u hu => hh u ⟨hu.1,hu.2.trans hs.2⟩)

theorem order₂ (h : Path V A a t) (hf : Poly n f) (ht : 0 ≤ t) (hc : 0 ≤ c)
    (hh : ∀ s ∈ Icc 0 t, |(V s).eval (gen A a (gen A a (gen A a f)))| ≤ c) :
    |(V t).eval f-(V 0).eval f-t*(V 0).eval (gen A a f)-
      t^2/2*(V 0).eval (gen A a (gen A a f))| ≤ c*t^3 := by
  obtain ⟨F,hF⟩ := h.extend hf
  obtain ⟨G,hG⟩ := h.extend (gen_poly A a hf)
  have hd (s) (hs : s ∈ Icc 0 t) : HasDerivAt F (G s) s := by
    rw [(hG s hs).1]
    exact (hF _ hs).2
  rw [← (hF _ (right_mem_Icc.mpr ht)).1,← (hF _ (left_mem_Icc.mpr ht)).1,
    ← (hG _ (left_mem_Icc.mpr ht)).1]
  exact variation₂ ht hc hd (fun s hs => (hG s hs).2) fun s hs =>
    (h.restrict hs.2).order₀ (gen_poly A a (gen_poly A a hf)) hs.1
      (fun u hu => hh u ⟨hu.1,hu.2.trans hs.2⟩)

end Path

#print axioms Path.order₂

end Seed
end
end Landau.Sharp
