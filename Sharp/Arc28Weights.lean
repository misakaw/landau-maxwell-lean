module
public import Sharp.Arc28Keys
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Arc

open Landau.Dynamics Landau.Velocity.Atom

variable {p q x y l u v z c : ℝ}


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

def start : Average where
  apply f := f initial
  mass := rfl
  add _ _ := rfl
  scale _ _ := rfl
  mono _ _ h := h initial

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

def next (q h e : ℝ) : Average where
  apply f := P (fun w => (f (step q h e w)+f (step q h (-e) w))/2)
  mass := by norm_num [P.mass]
  add f g := by
    rw [← P.add]
    exact congrArg P (funext fun w => by ring)
  scale c f := by
    rw [← P.scale]
    exact congrArg P (funext fun w => by ring)
  mono f g he := P.mono _ _ fun w =>
    div_le_div_of_nonneg_right (add_le_add (he _) (he _)) (by norm_num)

def moments (i : Key) := P (fun w => features w i)

theorem row_expect (q : ℝ) (L : List Term) :
    P (fun w => row q (features w) L) = row q P.moments L := by
  induction L with
  | nil => exact P.const 0
  | cons t L ih =>
    obtain ⟨a,j,i⟩ := t
    simp only [row]
    rw [P.add, P.scale,ih]
    rfl

theorem system_expect (q : ℝ) (i : Key) :
    P (fun w => system q (features w) i) = system q P.moments i :=
  P.row_expect _ _

theorem next_moments {e : ℝ} (he : e^2 = h*(2-h)) (i : Key) :
    (P.next q h e).moments i =
      P.moments i + h*P (fun w => drift (indices i) q h 1 w) := by
  change P (fun w => (Arc.mono (step q h e w) (indices i)+
      Arc.mono (step q h (-e) w) (indices i))/2) = _
  simp_rw [step_average _ _ he]
  rw [P.add,P.scale]
  rfl

end Average

#print axioms Average.next_moments

end Arc

end
end Landau.Sharp
