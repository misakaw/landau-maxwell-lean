module
public import Sharp.Stage29Action
public import Sharp.Roll29Plane
public import Sharp.Seed29Control
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Stage
variable {d : ℕ}

open Flex (Mat)
open scoped Matrix
variable {A B Q : Mat d} {Y u z : Space d} {i j k : Fin d} {s t : ℝ}
open Seed
open March (Readout)
open Landau.Sharp.Dual
variable {n : ℕ} {f : Space d → ℝ} {r c : ℝ}

theorem entry (h : Q.PosSemidef) (i j : Fin d) : |Q i j| ≤ Q.trace := by
  have hdiag (i : Fin d) : Q i i ≤ Q.trace :=
    Finset.single_le_sum (f:=fun k => Q k k) (fun _ _ => h.diag_nonneg) (Finset.mem_univ i)
  have hs : Q j i = Q i j := by
    simpa using congrArg (fun B : Mat d => B i j) h.isHermitian.eq
  have he (a b : Fin d) : (Q *ᵥ e b) a = Q a b := by
    simp [Matrix.mulVec,dotProduct,e]
  have hl (x : Space d) : 0 ≤ x ⬝ᵥ Q *ᵥ x := by
    simpa using h.dotProduct_mulVec_nonneg x
  have hp := hl (e i + e j)
  have hm := hl (e i - e j)
  simp only [add_dotProduct,sub_dotProduct,Roll.basis_dot,Matrix.mulVec_add,Matrix.mulVec_sub,
    Pi.add_apply,Pi.sub_apply,he,hs] at hp hm
  rw [abs_le]
  constructor <;> linarith only [hp,hm,hdiag i,hdiag j]

theorem inner_bound (h : r2 Y ≤ r) (i : Fin d) : |Y i| ≤ r+1 := by
  have hs : (Y i)^2 ≤ r := (Finset.single_le_sum (f:=fun k => Y k^2)
    (fun k _ => sq_nonneg _) (Finset.mem_univ i)).trans h
  rw [abs_le]
  constructor <;> linarith only [hs,sq_nonneg (Y i-1),sq_nonneg (Y i+1)]

namespace State
variable {X : State d}

structure Fits (X : State d) (r : ℝ) : Prop where
  ready : Ready X.Q
  mean : r2 X.m ≤ r
  trace : X.Q.trace ≤ r

theorem Fits.nn (h : X.Fits r) : 0 ≤ r := h.ready.psd.trace_nonneg.trans h.trace

theorem Fits.bounded (h : X.Fits r) : X.out ∈ Seed.bounded (r+1) := by
  refine ⟨X.m,X.Q,h.ready.wick _,?_⟩
  have hc := add_nonneg h.nn zero_le_one
  rw [Prod.norm_def]
  refine max_le ((pi_norm_le_iff_of_nonneg hc).mpr fun i => ?_)
    ((pi_norm_le_iff_of_nonneg hc).mpr fun i => (pi_norm_le_iff_of_nonneg hc).mpr fun j => ?_)
  · rw [Real.norm_eq_abs]
    exact inner_bound h.mean i
  rw [Real.norm_eq_abs]
  exact (entry h.ready.psd _ _).trans (h.trace.trans (le_add_of_nonneg_right zero_le_one))

theorem Fits.spin (h : X.Fits r) (ha : Roll.Simple A) (t : ℝ) : (X.spin A t).Fits r := by
  refine ⟨h.ready.rotate (ha.orthogonal' t),?_,?_⟩
  · exact (norm_rotate (ha.orthogonal t) X.m).trans_le h.mean
  exact (trace_rotate (ha.orthogonal t) X.Q).trans_le h.trace

theorem Fits.drift (h : X.Fits r) (ht : 0 ≤ t) : (X.drift t).Fits r := by
  refine ⟨h.ready.dilate (Real.exp_pos _),?_,?_⟩
  · simp only [State.drift,r2_smul]
    have he : Real.exp (-t)^2 ≤ 1 := by
      rw [← Real.exp_natCast_mul]
      exact Real.exp_le_one_iff.mpr (by norm_num; linarith)
    exact (mul_le_of_le_one_left (Finset.sum_nonneg fun i _ => sq_nonneg _) he).trans h.mean
  simp only [State.drift,Matrix.trace_smul,smul_eq_mul]
  exact (mul_le_of_le_one_left h.ready.psd.trace_nonneg
    (Real.exp_le_one_iff.mpr (by linarith))).trans h.trace

end State

#print axioms State.Fits.bounded
#print axioms State.Fits.spin
#print axioms State.Fits.drift

end Stage
end
end Landau.Sharp
