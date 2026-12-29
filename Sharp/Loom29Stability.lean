module
public import Sharp.March29Converge
@[expose] public section
namespace Landau.Sharp
open Set Filter Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Loom

open March (Grid)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {T b c ε δ h : ℝ} {g : Grid T} {i : ℕ}
  {A B : ℕ → E →L[ℝ] E} {x y : ℕ → E}
def Evolves (g : Grid T) (A : ℕ → E →L[ℝ] E) (x : ℕ → E) :=
  ∀ i, i < g.size → x (i+1) = x i + g.dt i • A i (x i)

def Bounded (g : Grid T) (A : ℕ → E →L[ℝ] E) (c : ℝ) :=
  ∀ i, i < g.size → ‖A i‖ ≤ c

theorem bound_step {A : E →L[ℝ] E} (ha : ‖A‖ ≤ c) (hh : 0 ≤ h) (x : E) :
    ‖x + h • A x‖ ≤ (1+c*h)*‖x‖ := by
  calc
    _ ≤ ‖x‖ + ‖h • A x‖ := norm_add_le _ _
    _ ≤ ‖x‖ + h*(c*‖x‖) := by
      rw [norm_smul,Real.norm_of_nonneg hh]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        ((A.le_opNorm x).trans (mul_le_mul_of_nonneg_right ha (norm_nonneg x))) hh)
    _ = _ := by ring

theorem Evolves.bound (hx : Evolves g A x) (ha : Bounded g A c)
    (hi : i ≤ g.size) : ‖x i‖ ≤ Real.exp (c*g.time i)*‖x 0‖ := by
  induction i with
  | zero => simp [g.first]
  | succ i ih =>
    rw [hx i hi]
    refine (bound_step (ha i hi) (g.nonneg hi) _).trans ?_
    have he : 1+c*g.dt i ≤ Real.exp (c*g.dt i) := by
      simpa only [add_comm] using Real.add_one_le_exp (c*g.dt i)
    refine (mul_le_mul he (ih (Nat.le_of_succ_le hi)) (norm_nonneg _)
      (Real.exp_pos _).le).trans_eq ?_
    rw [← mul_assoc,← Real.exp_add,← mul_add,add_comm (g.dt i),g.shift]

theorem Evolves.uniform (hx : Evolves g A x) (ha : Bounded g A c) (hc : 0 ≤ c)
    (hb : ‖x 0‖ ≤ b) (hi : i ≤ g.size) :
    ‖x i‖ ≤ Real.exp (c*T)*b :=
  (hx.bound ha hi).trans (mul_le_mul (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (g.mem hi).2 hc)) hb (norm_nonneg _) (Real.exp_pos _).le)

theorem separation {A B : E →L[ℝ] E} (ha : ‖A‖ ≤ c)
    (hd : ‖A-B‖ ≤ ε) (hh : 0 ≤ h) (x y : E) :
    ‖(x+h • A x) - (y+h • B y)‖ ≤ (1+c*h)*‖x-y‖+ε*‖y‖*h := by
  have he : (x+h • A x) - (y+h • B y) =
      (x-y + h • A (x-y)) + h • ((A-B) y) := by
    rw [map_sub,_root_.sub_apply,smul_sub,smul_sub]
    abel
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add (bound_step ha hh _) ?_)
  rw [norm_smul,Real.norm_of_nonneg hh,mul_comm _ h]
  exact mul_le_mul_of_nonneg_left (((A-B).le_opNorm y).trans
    (mul_le_mul_of_nonneg_right hd (norm_nonneg _))) hh

theorem Evolves.compare (hx : Evolves g A x) (hy : Evolves g B y)
    (ha : Bounded g A c) (hc : 0 ≤ c) (hb : 0 ≤ b)
    (hy' : ∀ i, i ≤ g.size → ‖y i‖ ≤ b) (he : 0 ≤ ε)
    (hd : Bounded g (fun i => A i-B i) ε) (hi : i ≤ g.size)
    (h₀ : x 0 = y 0) :
    ‖x i-y i‖ ≤ ε*b*g.time i*Real.exp (c*g.time i) := by
  induction i with
  | zero => simp [h₀,g.first]
  | succ i ih =>
    rw [hx _ hi,hy _ hi]
    have hh := g.nonneg hi
    have hp := Nat.le_of_succ_le hi
    have hu := March.growth hc (mul_nonneg he hb) (g.mem hp).1 hh
    rw [g.shift] at hu
    exact (separation (ha i hi) (hd i hi) hh _ _).trans ((add_le_add
      (mul_le_mul_of_nonneg_left (ih hp) (by positivity))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hy' _ hp) he) hh)).trans hu)

#print axioms Evolves.uniform
#print axioms Evolves.compare

end Loom
end
end Landau.Sharp
