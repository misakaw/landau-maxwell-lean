module
public import Sharp.Sill29Frame
public import Sharp.Sill29Modes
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

namespace Frame
variable (f : Frame) (k : Fin (q+1)) (c : ℝ)

theorem coords (p : Index (q+1)) :
    Bounded view 1 (fun y => f.piece k c 1 y p) := by
  cases p with
  | one => exact Bounded.const _ _ _
  | signal => exact Bounded.const _ _ _
  | pos i =>
    rcases Fin.eq_self_or_eq_succAbove k i with hi|⟨u,hi⟩ <;> subst i
    · simp only [piece,pack,join_hot]
      exact ((Bounded.letter_mem view (.F : Coord q)).scale _)
    · simp only [piece,pack,join_cold]
      exact ((Bounded.letter_mem view (.G u)).scale _)
  | vel i =>
    rcases Fin.eq_self_or_eq_succAbove k i with hi|⟨u,hi⟩ <;> subst i
    · simp only [piece,pack,join_hot]
      exact ((Bounded.letter_mem view (.H : Coord q)).scale _)
    · simp only [piece,pack,join_cold]
      exact ((Bounded.letter_mem view (.J u)).scale _)
  | cov i j =>
    rcases Fin.eq_self_or_eq_succAbove k i with hi|⟨u,hi⟩ <;> subst i <;>
      rcases Fin.eq_self_or_eq_succAbove k j with hj|⟨v,hj⟩ <;> subst j <;>
      simp only [piece,pack,main,block_hh,block_hc,block_ch,block_cc,top,side,base]
    · exact ((Bounded.const _ _ _).add (deg_trC.scale _))
    · exact ((Bounded.letter_mem view (.R v)).scale _)
    · exact ((Bounded.letter_mem view (.R u)).scale _)
    · exact ((Bounded.const _ _ _).sub ((Bounded.letter_mem view (.C u v)).scale _))
  | rate i j =>
    rcases Fin.eq_self_or_eq_succAbove k i with hi|⟨u,hi⟩ <;> subst i <;>
      rcases Fin.eq_self_or_eq_succAbove k j with hj|⟨v,hj⟩ <;> subst j <;>
      simp only [piece,pack,tangent,block_hh,block_hc,block_ch,block_cc,top₁,side₁,base₁]
    · exact ((Bounded.const _ _ _).add (deg_trC.scale _)).add (deg_trD.scale _)
    · exact ((Bounded.letter_mem view (.R v)).scale _).add ((Bounded.letter_mem view (.U v)).scale _)
    · exact ((Bounded.letter_mem view (.R u)).scale _).add ((Bounded.letter_mem view (.U u)).scale _)
    · exact ((Bounded.const _ _ _).sub ((Bounded.letter_mem view (.C u v)).scale _)).sub
        ((Bounded.letter_mem view (.D u v)).scale _)

theorem commute (d : Data) (a : ℝ) (x : State q) (u : Fin q) (t : ℝ) (p : Index (q+1)) :
    f.piece k c 1 (step d a x u t) p =
      delta (f.piece k c 1 x p) (f.piece k c 0 (gust d a x u) p)
        (f.piece k c 0 (wind d x) p) t := by
  obtain ⟨hC,hD⟩ := tr_step d a x u t
  cases p with
  | one | signal => simp [piece,pack,delta]
  | pos i | vel i =>
    rcases Fin.eq_self_or_eq_succAbove k i with hi|⟨u,hi⟩ <;> subst i <;>
      simp only [piece,pack,join_hot,join_cold,step,gust,wind,Pi.zero_apply,delta] <;>
      ring
  | cov i j | rate i j =>
    rcases Fin.eq_self_or_eq_succAbove k i with hi|⟨u,hi⟩ <;> subst i <;>
      rcases Fin.eq_self_or_eq_succAbove k j with hj|⟨v,hj⟩ <;> subst j <;>
      simp only [piece,pack,main,tangent,block_hh,block_hc,block_ch,block_cc,
        top,side,base,top₁,side₁,base₁,hC,hD] <;>
      simp only [step,gust,wind,delta] <;> ring

theorem expansion (d : ℝ → Data) (r a : ℝ) (x : State q) (p : Index (q+1)) :
    Coeff (system q a d) r x (fun y => f.piece k c 1 y p)
      (fun u => f.piece k c 0 (gust (d r) a x u) p)
      (fun _ => f.piece k c 0 (wind (d r) x) p) := by
  intro u
  change Expansion (fun t => f.piece k c 1 (step (d r) a x u t) p) _ _ _
  simp_rw [commute]
  exact Expansion.plain _ _ _

#print axioms coords
#print axioms expansion
end Frame

end Sill
end
end Landau.Sharp
