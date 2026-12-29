module
public import Sharp.Loom29Limit
public import Sharp.Loom29Exchange
@[expose] public section
namespace Landau.Sharp
open Set Filter Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Loom

variable {ι Ω Λ : Type*} [Fintype Ω] [Fintype Λ] [DecidableEq ι]
  {n : ℕ} {s h : ℝ}
  {w : Ω → ℝ} {P Q : Ω → Table ι}
open March (Grid)
variable {T : ℝ} {G : ℕ → Grid T} {g : Grid T}
variable {v : Λ → ℝ}
  {R S : ℕ → ℕ → Ω → Table ι} {U V : ℕ → ℕ → Λ → Table ι}
/-- Two sets of innovations need match only the order-h average and
the order-sqrt(h) pair products in the limit. Their alphabets, weights
and higher moments can differ. -/
def Matching (G : ℕ → Grid T) (w : Ω → ℝ) (R S : ℕ → ℕ → Ω → Table ι)
    (v : Λ → ℝ) (U V : ℕ → ℕ → Λ → Table ι) : Prop :=
  ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop → ∀ i : ℕ → ℕ, (∀ m, i m < (G (φ m)).size) →
    ∃ ψ : ℕ → ℕ, Tendsto ψ atTop atTop ∧ ∃ (P Q : Ω → Table ι) (A B : Λ → Table ι),
      Tendsto (fun m => R (φ (ψ m)) (i (ψ m))) atTop (𝓝 P) ∧
      Tendsto (fun m => S (φ (ψ m)) (i (ψ m))) atTop (𝓝 Q) ∧
      Tendsto (fun m => U (φ (ψ m)) (i (ψ m))) atTop (𝓝 A) ∧
      Tendsto (fun m => V (φ (ψ m)) (i (ψ m))) atTop (𝓝 B) ∧
      meanDrift w Q = meanDrift v B ∧ squareField w P = squareField v A

variable [Fintype ι]

def operators (n : ℕ) (G : ℕ → Grid T) (w : Ω → ℝ) (R S : ℕ → ℕ → Ω → Table ι)
    (m : ℕ) := generator n w (R m) (S m) (G m)

theorem Matching.paired (h : Matching G w R S v U V) (hg : March.Fine G) (n : ℕ) :
    Paired G (operators n G w R S) (operators n G v U V) := by
  intro φ hφ i hi
  obtain ⟨ψ,hψ,P,Q,A,B,hp,hq,ha,hb,hd,hs⟩ := h φ hφ i hi
  have hr := (root_tendsto hg hφ hi).comp hψ
  have hx := coeff_tendsto n w hp hq hr
  have hy := coeff_tendsto n v ha hb hr
  rw [hd,hs] at hx
  exact ⟨ψ,hψ,_,(action.continuous.tendsto _).comp hx,(action.continuous.tendsto _).comp hy⟩

theorem Matching.moments (h : Matching G w R S v U V) (hg : March.Fine G)
    {X Y : ℕ → ℕ → Row (Slots ι n)} {z : Row (Slots ι n)}
    (hx : ∀ᶠ m in atTop, Propagates n (G m) w (R m) (S m) (X m))
    (hy : ∀ᶠ m in atTop, Propagates n (G m) v (U m) (V m) (Y m))
    (h₀ : ∀ᶠ m in atTop, X m 0 = z ∧ Y m 0 = z) :
    Tendsto (fun m => X m (G m).size - Y m (G m).size) atTop (𝓝 0) :=
  (h.paired hg n).exchange (hx.mono fun _ hh => hh.evolves)
    (hy.mono fun _ hh => hh.evolves) h₀

#print axioms Matching.paired
#print axioms Matching.moments

end Loom
end
end Landau.Sharp
