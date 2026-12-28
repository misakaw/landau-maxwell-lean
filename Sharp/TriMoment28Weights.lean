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

/-- A normalized positive linear average on the real-valued tests.
No continuity assumption is needed for a finite tree. -/
structure Average where
  apply : (State → ℝ) → ℝ
  mass : apply (fun _ => 1) = 1
  add : ∀ f g, apply (fun w => f w+g w) = apply f+apply g
  scale : ∀ c f, apply (fun w => c*f w) = c*apply f
  mono : ∀ f g, (∀ w, f w ≤ g w) → apply f ≤ apply g

namespace Average

instance : CoeFun Average (fun _ => (State → ℝ) → ℝ) := ⟨Average.apply⟩

def start (n : ℕ) : Average where
  apply f := f (initial n)
  mass := rfl
  add _ _ := rfl
  scale _ _ := rfl
  mono _ _ h := h (initial n)

variable (P : Average)

theorem const (c : ℝ) : P (fun _ => c) = c := by
  simpa only [mul_one,P.mass] using P.scale c (fun _ => 1)

theorem sub (f g : State → ℝ) :
    P (fun w => f w-g w) = P f-P g := by
  simpa only [neg_one_mul,sub_eq_add_neg] using
    (P.add f (fun w => -1*g w)).trans (congrArg (P f+·) (P.scale (-1) g))

theorem bound {f g : State → ℝ} (h : ∀ w, |f w| ≤ g w) : |P f| ≤ P g := by
  apply abs_le.mpr
  exact ⟨by
    rw [← neg_one_mul,← P.scale]
    apply P.mono
    exact fun w => by rw [neg_one_mul];exact (abs_le.mp (h w)).1,
    P.mono _ _ fun w => (abs_le.mp (h w)).2⟩

def next (J : Scheme) (m : Mode) (q h e : ℝ) : Average where
  apply f := P (fun w => J.branches m q h e w f)
  mass := by norm_num [Scheme.branches,Scheme.average,P.mass]
  add f g := by
    rw [← P.add]
    exact congrArg P (funext fun w => by unfold Scheme.branches Scheme.average;ring)
  scale c f := by
    rw [← P.scale]
    exact congrArg P (funext fun w => by unfold Scheme.branches Scheme.average;ring)
  mono f g he := P.mono _ _ fun w =>
    div_le_div_of_nonneg_right (add_le_add
      (div_le_div_of_nonneg_right (add_le_add (he _) (he _)) (by norm_num))
      (div_le_div_of_nonneg_right (add_le_add (he _) (he _)) (by norm_num))) (by norm_num)

variable (M : Model ι)

def moments (i : ι) := P (fun w => features M.indices (lift w) i)

theorem row_expect (q : ℝ) (L : Row ι) :
    P (fun w => weighted q (features M.indices (lift w)) L) =
      weighted q (P.moments M) L := by
  induction L with
  | nil => exact P.const 0
  | cons t L ih =>
    obtain ⟨a,j,i⟩ := t
    simp only [weighted]
    rw [P.add,P.scale,ih]
    rfl

theorem div (f : State → ℝ) (c : ℝ) : P (fun w => f w/c) = P f/c := by
  simp only [div_eq_inv_mul,P.scale]

theorem system_expect (q : ℝ) (i : ι) :
    P (fun w => M.table.system q (features M.indices (lift w)) i) =
      M.table.system q (P.moments M) i := by
  simp only [Table.system,P.div,P.row_expect]

theorem next_moments (J : Scheme) {e : ℝ} (he : e^2 = h*factor h) (i : ι) :
    (P.next J M.mode q h e).moments M i =
      P.moments M i + h*P (fun w => J.drift M.mode (M.indices i) q h 1 w) := by
  change P (fun w => J.branches M.mode q h e w
    (fun z => TriMoment.mono (lift z) (M.indices i))) = _
  simp_rw [J.branch_average _ _ _ he]
  rw [P.add,P.scale]
  rfl

end Average

#print axioms Average.next_moments

end
end Landau.Sharp.TriMoment
