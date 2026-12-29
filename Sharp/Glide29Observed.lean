module
public import Sharp.Glide29Packet
public import Sharp.Glide29Dense
public import Sharp.Glide29Weak
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Glide
variable {d : ℕ}

open Landau.Velocity.LocalLimit
variable {f g b a p q : Space d → ℝ} {c h t K : ℝ} {k : Fin d}
variable {z : Space d → ℝ} {r s L M C A : ℝ}
variable {F P : ℕ → Space d → ℝ}
open Landau.Sharp.Dual Dual.SplitHeat Landau.Velocity.Atom Landau.Angular
variable {u : Space d → ℝ} {W : Hot.Form d} {V : ℕ → ℝ}
variable {R : ℕ → Packet d} {μ : Measure (Space d)}

def Weak (R : ℕ → Packet d) (μ : Measure (Space d)) :=
  ∀ φ : Space d → ℝ, Continuous φ → HasCompactSupport φ →
    Tendsto (fun n => pairing (R n).prob φ) atTop (𝓝 (pairing μ φ))

def Second (R : ℕ → Packet d) (M : ℝ) :=
  ∀ᶠ n in atTop, Integrable Walk.weight (R n).prob ∧ (∫ x, Walk.weight x ∂(R n).prob) ≤ M

def Fourth (R : ℕ → Packet d) (z : Space d → ℝ) :=
  ∃ M, ∀ᶠ n in atTop, Integrable (fun x => z x^4) (R n).prob ∧
    (∫ x, z x^4 ∂(R n).prob) ≤ M

theorem sequence_test (k : Fin d) (hb : ∀ᶠ n in atTop, (R n).Bounded c L)
    (hz : Continuous z) (h₄ : Fourth R z)
    (hw : Tendsto (fun n => (R n).signed z) atTop (𝓝 A)) :
    Test (fun n => (R n).density) (fun n => (R n).score k)
      (fun n => (R n).cost k) L z A := by
  obtain ⟨M,hM⟩ := h₄
  refine ⟨_,M,hw,?_⟩
  filter_upwards [hb,hM] with n hn hm
  have he := hn.fourth (z:=z) hm.1 hm.2
  exact ⟨hn.meas k hz,he,fun _ => hn.error hz he⟩

theorem weak_strong [IsProbabilityMeasure μ] (hd : 2 ≤ d)
    (hc : 0 ≤ c) (hb : ∀ᶠ n in atTop, (R n).Bounded c L) (hm : Second R M)
    (hw : Weak R μ) (he : μ = densityMeasure g) (hs : Smooth k g q) :
    Strong k (fun n => (R n).density) (fun n => (R n).score k) g q c (3*c^2) := by
  refine ⟨hc,hs,hb.mono fun n hn => hn.regular k,?_⟩
  exact from_weak (C:=1+c) hd ⟨hs.int,hs.nonneg⟩ he hw
    (hb.mono fun n hn => ⟨rfl,hn.bv⟩) hm

theorem weak_poly [IsProbabilityMeasure (law u)] (hd : 2 ≤ d)
    (hc : 0 ≤ c) (hL : 0 ≤ L)
    (hb : ∀ᶠ n in atTop, (R n).Bounded c L) (hm : Second R M)
    (hw : Weak R (law u)) (ht : Tails (law u)) (hh : Detect (law u))
    (hu : ContDiff ℝ ∞ u) (hW : Hot.Represented W (law u))
    (hp : ∀ i, MemLp (X i u) 2 (law u))
    (h₄ : ∀ {n z}, Poly n z → Fourth R z)
    (k : Fin d) (a : ℝ)
    (hz : ∀ {n z}, Poly n z → Tendsto (fun m => (R m).signed z) atTop (𝓝 (a*W z))) :
    Tendsto (fun m => (R m).cost k) atTop (𝓝 (a*W (D k u))) := by
  have hs := smooth_law hu (k:=k) (hp (.inl k))
  have hh' := weak_strong hd hc hb hm hw rfl hs
  exact hh'.of_poly a ht hh hu hW hp hL
    (fun h => sequence_test k hb h.smooth.continuous (h₄ h) (hz h))

#print axioms weak_strong
#print axioms weak_poly

end Glide
end
end Landau.Sharp
