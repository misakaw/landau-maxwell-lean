module
public import Sharp.Sill29Ties
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Sill
variable {d : ℕ}

open LatticeFlow (Bounded Coeff Motion Expansion Regular poly)
variable {q : ℕ} {i j u : Fin q} {a b c t : ℝ}
open SingleAxis (join join_hot join_cold block block_hh block_hc block_ch block_cc)
open Recursion (Index pack)
open Flex (Mat)
variable {k : Fin (q+1)} {x : State q}
open Hinge (Coefs)
variable {d : Data} {f : Frame} {w v : Coefs}

open SingleAxis (axis hot_vec cold_vec hot_right hot_left cold_left cold_right
  at_hot at_cold)
open Recursion (swing mean velocity cov)
open scoped Matrix
variable (k : Fin (q+1)) (x : State q) (u : Fin q) (c a : ℝ)

theorem Ties.position (h : Ties d f) :
    swing k (axis k u) f.B f.S *ᵥ mean (f.piece k c 1 x) +
        (-(c*a)) • axis k u =
      mean (f.piece k c 0 (gust d a x u)) := by
  have he : mean (f.piece k c 1 x) = join k (c*x.F) (fun i => c*x.G i) := rfl
  have hf : mean (f.piece k c 0 (gust d a x u)) =
      join k (c*(gust d a x u).F) (fun i => c*(gust d a x u).G i) := rfl
  rw [he,hf]
  funext i
  rcases Fin.eq_self_or_eq_succAbove k i with hi|⟨v,hi⟩ <;> subst i <;>
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,hot_vec,cold_vec,at_hot,
      at_cold,join_hot,join_cold,gust,h.S,h.B,diag] <;> ring

theorem Ties.speed (h : Ties d f) :
    swing k (axis k u) f.u f.s *ᵥ mean (f.piece k c 1 x) +
      swing k (axis k u) f.B f.S *ᵥ velocity (f.piece k c 1 x) =
      velocity (f.piece k c 0 (gust d a x u)) := by
  have he : mean (f.piece k c 1 x) = join k (c*x.F) (fun i => c*x.G i) := rfl
  have hf : velocity (f.piece k c 1 x) =
      join k (c*f.s*x.H) (fun i => c*f.s*x.J i) := rfl
  have hg : velocity (f.piece k c 0 (gust d a x u)) =
      join k (c*f.s*(gust d a x u).H) (fun i => c*f.s*(gust d a x u).J i) := rfl
  rw [he,hf,hg]
  funext i
  rcases Fin.eq_self_or_eq_succAbove k i with hi|⟨v,hi⟩ <;> subst i
  · simp only [Pi.add_apply,hot_vec,join_cold,join_hot]
    rw [mul_assoc c f.s (gust d a x u).H,h.hot]
    ring
  simp only [Pi.add_apply,cold_vec,join_cold,join_hot,at_cold,gust,h.S,diag]
  ring

#print axioms Ties.speed

end Sill
end
end Landau.Sharp
