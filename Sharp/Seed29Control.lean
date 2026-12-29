module
public import Sharp.Seed29Uniform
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
variable {V W : Readout d} {r c t : ℝ} {b : Space d}

structure Small (A : Mat d) (a : Space d) (r : ℝ) : Prop where
  drift : ∀ i j, |A i j| ≤ r
  heat : ∀ i, |a i| ≤ r

theorem Small.mem {S : Set (Readout d)} (h : Small A a r) (hu : U ∈ S) :
    derived A a U ∈ layer S r :=
  ⟨U,hu,A,a,h.drift,h.heat,rfl⟩

/-- A segment records its endpoint readouts as well as the uniform
bounds for a constant generator along the interpolating path. -/
def Segment (U V : Readout d) (A : Mat d) (a : Space d) (t r : ℝ) : Prop :=
  ∃ p, Box p A a t r ∧ p 0 = U ∧ p t = V

theorem Segment.small (h : Segment U V A a t r) : Small A a r := by
  obtain ⟨_,hp,_⟩ := h
  exact ⟨hp.drift,hp.heat⟩

theorem Segment.left (h : Segment U V A a t r) : U ∈ bounded r := by
  obtain ⟨_,hp,rfl,_⟩ := h
  exact hp.space 0 (left_mem_Icc.mpr hp.time)

def Tested (f : Space d → ℝ) (r c : ℝ) :=
  ∀ ⦃U V : Readout d⦄ ⦃A a t⦄, Segment U V A a t r →
    |V.eval f-U.eval f| ≤ c*t ∧
    |V.eval f-U.eval f-t*U.eval (gen A a f)| ≤ c*t^2 ∧
    |V.eval f-U.eval f-t*U.eval (gen A a f)-
      t^2/2*U.eval (gen A a (gen A a f))| ≤ c*t^3

structure Control (f : Space d → ℝ) (r c : ℝ) : Prop where
  nn : 0 ≤ c
  poly : ∃ n, Poly n f
  base : Tested f r c
  once : ∀ U ∈ layer (bounded r) r, |U.eval f| ≤ c
  twice : ∀ U ∈ layer (layer (bounded r) r) r, |U.eval f| ≤ c
  thrice : ∀ U ∈ layer (layer (layer (bounded r) r) r) r, |U.eval f| ≤ c

theorem control (r : ℝ) (hf : Poly n f) : ∃ c, Control f r c := by
  let S := bounded (d:=d) r
  have h₁ : Tame (layer S r) := Tame.layer (tame r) r
  have h₂ : Tame (layer (layer S r) r) := Tame.layer h₁ r
  have h₃ : Tame (layer (layer (layer S r) r) r) := Tame.layer h₂ r
  obtain ⟨a,ha,ha'⟩ := h₁ hf
  obtain ⟨b,hb,hb'⟩ := h₂ hf
  obtain ⟨c,hc,hc'⟩ := h₃ hf
  obtain ⟨m,hm,hm'⟩ := uniform r hf
  refine ⟨m+a+b+c,by positivity,⟨n,hf⟩,?_,fun U hu => (ha' U hu).trans (by linarith),
    fun U hu => (hb' U hu).trans (by linarith),fun U hu => (hc' U hu).trans (by linarith)⟩
  rintro _ _ _ _ _ ⟨p,hp,rfl,rfl⟩
  have ht := hp.time
  have hl : m ≤ m+a+b+c := by linarith
  obtain ⟨x,y,z⟩ := hm' hp
  exact ⟨x.trans (mul_le_mul_of_nonneg_right hl ht),
    y.trans (mul_le_mul_of_nonneg_right hl (sq_nonneg _)),
    z.trans (mul_le_mul_of_nonneg_right hl (by positivity))⟩

theorem Control.first (h : Control f r c) (hs : Segment U V A a t r) (hb : Small B b r) :
    |V.eval (gen B b f)-U.eval (gen B b f)| ≤ c*t := by
  obtain ⟨n,hf⟩ := h.poly
  obtain ⟨p,hp,rfl,rfl⟩ := hs
  exact hp.path.order₀ (gen_poly B b hf) hp.time fun s hs =>
    h.twice _ (hb.mem (hp.layer (hp.space _ hs)))

theorem Control.second (h : Control f r c) (hs : Segment U V A a t r) (hb : Small B b r) :
    |V.eval (gen B b (gen B b f))-U.eval (gen B b (gen B b f))| ≤ c*t := by
  obtain ⟨n,hf⟩ := h.poly
  obtain ⟨p,hp,rfl,rfl⟩ := hs
  exact hp.path.order₀ (gen_poly B b (gen_poly B b hf)) hp.time fun s hs =>
    h.thrice _ (hb.mem (hb.mem (hp.layer (hp.space _ hs))))

#print axioms control
#print axioms Control.second

end Seed
end
end Landau.Sharp
