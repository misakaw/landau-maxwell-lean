module
public import Sharp.Hinge29Course
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Hinge
variable {d : ℕ}

open Flex (Mat)
open Rim (Orth orbit)
open Matrix (vecMulVec)
open Roll (blade turn unit)
open scoped Matrix
variable {A B O Q : Mat d} {x u z : Space d} {i j k : Fin d}
    {a b c t h s r α : ℝ}
open Landau.Sharp.Dual Dual.SplitHeat Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open Landau.Velocity.Walk
open March (Grid)
open BeamModel (beta)
open Intrinsic
variable {T ξ l θ δ : ℝ}
open Roll (Draw Pair Sign cold coldAngle hot hotAngle)
open Branch (Word Mesh)
variable {g : Grid T} {m : Mesh d T} {w : m.Words} {n N : ℕ}
theorem Fixed.entry (ho : Fixed k O) (i j : Fin d) : O i j ∈ Icc (-1:ℝ) 1 := by
  have he := congrArg (fun A : Mat d => A i i) (show O*Oᵀ = 1 from ho.orth)
  simp only [Matrix.mul_apply,Matrix.transpose_apply,← sq,Matrix.one_apply_eq] at he
  have hh : O i j ^ 2 ≤ 1 :=
    (Finset.single_le_sum (f:=fun b => O i b ^ 2) (fun b _ => sq_nonneg (O i b))
      (Finset.mem_univ j)).trans_eq he
  exact ⟨by nlinarith only [hh,sq_nonneg (O i j+1)],by nlinarith only [hh,sq_nonneg (O i j-1)]⟩

theorem fixed_closed (k : Fin d) : IsClosed {O : Mat d | Fixed k O} := by
  have he : {O : Mat d | Fixed k O} =
      {O : Mat d | O*Oᵀ = 1} ∩ {O : Mat d | O *ᵥ e k = e k} := by
    ext O
    exact ⟨fun h => ⟨h.orth,h.axis⟩,fun h => ⟨h.1,h.2⟩⟩
  rw [he]
  exact (isClosed_eq (by fun_prop) continuous_const).inter
    (isClosed_eq (by fun_prop) continuous_const)

theorem fixed_compact (k : Fin d) : IsCompact {O : Mat d | Fixed k O} := by
  let box := {P : Mat d | ∀ i j, P i j ∈ Icc (-1:ℝ) 1}
  have hb : IsCompact box := by
    exact isCompact_pi_infinite fun _ => isCompact_pi_infinite fun _ => isCompact_Icc
  exact hb.of_isClosed_subset (fixed_closed k) (fun O ho i j => Fixed.entry ho i j)

variable {G : ℕ → Grid T} {φ i₀ : ℕ → ℕ} {v : ℕ → Mat d}

/-- A selected step and its orientation have a jointly convergent
subsequence, for arbitrary deterministic choices of the cold words. -/
theorem frames_subseq (hd : 4 ≤ d) (hT : 0 < T) (k : Fin d)
    (hs : ∀ m, i₀ m < (G (φ m)).size) (ho : ∀ m, Fixed k (v m)) :
    ∃ ψ : ℕ → ℕ, Tendsto ψ atTop atTop ∧
     ∃ r ∈ Icc (0:ℝ) 1, ∃ O : Mat d, Fixed k O ∧
       Tendsto (fun m => node d (G (φ (ψ m))) (i₀ (ψ m))) atTop (𝓝 r) ∧
       Tendsto (fun m => v (ψ m)) atTop (𝓝 O) := by
  let : FirstCountableTopology (Mat d) :=
    inferInstanceAs (FirstCountableTopology (Fin d → Fin d → ℝ))
  let f (m : ℕ) := (node d (G (φ m)) (i₀ m),v m)
  have hf (m : ℕ) : f m ∈ Icc (0:ℝ) 1 ×ˢ {O : Mat d | Fixed k O} :=
    ⟨(grid hd hT (G (φ m))).mem (hs m).le,ho m⟩
  obtain ⟨⟨r,O⟩,⟨hr,hO⟩,ψ,hψ,hf'⟩ :=
    (isCompact_Icc.prod (fixed_compact k)).tendsto_subseq hf
  exact ⟨ψ,hψ.tendsto_atTop,r,hr,O,hO,(continuous_fst.tendsto _).comp hf',
    (continuous_snd.tendsto _).comp hf'⟩

#print axioms fixed_compact
#print axioms frames_subseq

end Hinge
end
end Landau.Sharp
