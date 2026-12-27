module
public import Sharp.ChordMean
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}


namespace Chord

def binary (x y : Space d) : Avg (Space d) where
  val f := (f x+f y)/2
  const _ := by ring
  add _ _ := by ring
  mul _ _ := by ring
  mono h := div_le_div_of_nonneg_right (add_le_add (h x) (h y)) (by norm_num)

def kick (M : Space d) (h : ℝ) (a : Event d) (x : Space d) :=
  binary (turn h a x + shift M h a) (turn h a x - shift M h a)

def cond (M : ℝ → Space d) (h : ℝ) (z : Space d) : History d → Avg (Space d)
  | [] => Avg.pure z
  | a::w => (cond M h z w).bind (kick (M (w.length*h)) h a)

def conditionalStep (M : Space d) (h : ℝ) (a : Event d) (f : Space d → ℝ)
    (x : Space d) := kick M h a x f

def projection (A : Avg (Space d)) (p : Space d → Space d) : Space d :=
  fun i => A fun y => p y i

def condGrad (M : Space d) (h : ℝ) (a : Event d) (p : Space d → Space d)
    (x : Space d) := dual h a (projection (kick M h a x) p)

theorem cond_cons (M : ℝ → Space d) (h : ℝ) (z : Space d) (a : Event d)
    (w : History d) (f : Space d → ℝ) :
    cond M h z (a::w) f =
      cond M h z w (conditionalStep (M (w.length*h)) h a f) := rfl

theorem projection_pair (A : Avg (Space d)) (p : Space d → Space d) (x : Space d) :
    pairV (projection A p) x = A (fun y => pairV (p y) x) := A.pair p x

theorem projection_dual (A : Avg (Space d)) (M : Space d) (h : ℝ) (a : Event d)
    (p : Space d → Space d) :
    projection A (condGrad M h a p) =
      dual h a (projection (A.bind (kick M h a)) p) := by
  ext i
  rw [← pair_basis (projection A (condGrad M h a p)) i,← pair_basis (dual h a _) i]
  rw [projection_pair,← duality,projection_pair]
  change A _ = A (fun y => kick M h a y (fun x => pairV (p x) (turn h a (e i))))
  refine congrArg A.val (funext fun y => ?_)
  rw [condGrad,← duality,projection_pair]

theorem projection_binary (x y : Space d) (p : Space d → Space d) (i : Fin d) :
    projection (binary x y) p i = (p x i+p y i)/2 := rfl

theorem projection_bound (A : Avg (Space d)) (p : Space d → Space d)
    {B : ℝ} (hb : ∀ x i, |p x i| ≤ B) (i : Fin d) :
    |projection A p i| ≤ B := A.abs fun x => hb x i

theorem avg_exchange (A : Avg (Space d)) (f : Event d → Space d → ℝ) :
    uniform (fun a => A (f a)) = A (fun x => uniform fun a => f a x) := by
  unfold uniform
  rw [A.mul,A.sum Finset.univ f]

theorem kick_equal (M : ℝ → Space d) (hm : ∀ i, Continuous (fun t => M t i))
    (h t : ℝ) (x : Space d) (f : Space d → ℝ) :
    uniform (fun a => conditionalStep (M t) h a f x) =
      (maxwellSystem M hm).average h t f x := by
  rw [System.average,uniform_pair,uniform_pair (ι := Channel d)]
  have he : (1-2*h) • x = x + h • (-2:ℝ) • x := by
    ext i
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  refine congrArg uniform (funext fun a => ?_)
  rcases a with i|⟨i,j⟩
  · simp only [conditionalStep,kick,binary,turn,shift,he,System.jump,maxwellSystem,
      maxwellNoise,move,ite_true,ite_false,Bool.false_eq_true]
    ring
  simp only [conditionalStep,kick,binary,turn,shift,he,System.jump,maxwellSystem,
    maxwellNoise,move]
  simp [spinCoeff,smul_smul,sub_eq_add_neg]

#print axioms projection_dual
#print axioms kick_equal

end Chord

end
end Landau.Sharp
