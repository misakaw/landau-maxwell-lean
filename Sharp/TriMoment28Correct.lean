module
public import Sharp.TriMoment28Scheme
@[expose] public section
namespace Landau.Sharp.TriMoment
noncomputable section
open Digits.Uni
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

open Set Filter Topology
variable {h q c : ℝ} {ι : Type}

namespace Scheme
variable (J : Scheme) (m : Mode)

theorem noise_at (j : Bool) (q : ℝ) (w : State) (i : ℕ) (hi : i < 11) :
    2*(J.jet m j q 0 1 w (ix i)).noise = noise m j q (lift w) i := by
  rw [J.noise_eq,show (ix i).val = i from Nat.mod_eq_of_lt hi]

theorem drift_at (q : ℝ) (w : State) (i : ℕ) (hi : i < 11) :
    (J.jet m true q 0 1 w (ix i)).drift + (J.jet m false q 0 1 w (ix i)).drift =
      action m q (lift w) i := by
  rw [J.drift_pair,show (ix i).val = i from Nat.mod_eq_of_lt hi]

theorem first (j : Bool) (q : ℝ) (w : State) (I : List ℕ)
    (hr : ∀ i ∈ I, i < 11) :
    2*(monomial 0 (J.jet m j q 0 1 w) I).noise =
      variation (lift w) (noise m j q (lift w)) I := by
  induction I with
  | nil => simp [monomial,variation]
  | cons i I ih =>
    have he := J.noise_at m j q w i (hr i (by simp))
    have hh := ih fun u hu => hr u (List.mem_cons_of_mem _ hu)
    simp only [monomial,Jet.mul,variation,zero_mul,add_zero,J.base,mono_base,← he,← hh]
    unfold lift
    ring

theorem second (q : ℝ) (w : State) (I : List ℕ) (hr : ∀ i ∈ I, i < 11) :
    J.part m true I q 0 1 w + J.part m false I q 0 1 w = generator m q (lift w) I := by
  induction I with
  | nil => simp [part,monomial,generator]
  | cons i I ih =>
    have h₀ := hr i (by simp)
    have h₁ : ∀ u ∈ I, u < 11 := fun u hu => hr u (List.mem_cons_of_mem _ hu)
    rw [generator,← J.drift_at m q w i h₀,← ih h₁,
      ← J.noise_at m true q w i h₀,← J.noise_at m false q w i h₀,
      ← J.first m true q w I h₁,← J.first m false q w I h₁]
    simp only [part,monomial,Jet.mul,zero_mul,add_zero,J.base,mono_base,factor]
    unfold lift
    ring

theorem correct (M : Model ι) (q : ℝ) (w : State) (i : ι) :
    J.drift M.mode (M.indices i) q 0 1 w =
      M.table.system q (features M.indices (lift w)) i := by
  rw [drift,J.second _ _ _ _ (M.range i),M.closes]

end Scheme

#print axioms Scheme.correct

end
end Landau.Sharp.TriMoment
