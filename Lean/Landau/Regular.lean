module

public import Landau.FourthMoment

@[expose] public section

/-!
# A regular velocity slice and its scalar products

The inputs are smoothness, the second moments, and the square-integrable
derivatives listed in Section 2. No integration-by-parts formula is part of
the input. The measure is exp(u) times Lebesgue measure.
-/

namespace Landau.Velocity
open MeasureTheory
open scoped ContDiff RealInnerProductSpace
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

variable {d : ℕ} {u f g : Space d → ℝ}

def bracket (u f g : Space d → ℝ) := ∫ x, f x * g x ∂law u
def energy (u f : Space d → ℝ) := bracket u f f
def temp (u : Space d → ℝ) (i : Fin d) := energy u (fun x => x i)
def info (u : Space d → ℝ) (i : Fin d) := energy u (D i u)

theorem mean_pair (hf : MemLp f 2 (law u)) (hg : MemLp g 2 (law u)) :
    Mean (law u) (bracket u f g) (fun x => f x*g x) := ⟨hf.integrable_mul hg,rfl⟩

theorem bracket_inner (hf : MemLp f 2 (law u)) (hg : MemLp g 2 (law u)) :
    bracket u f g = ⟪hf.toLp f,hg.toLp g⟫ := (mean_inner hf hg).value

theorem bracket_comm (u f g : Space d → ℝ) : bracket u f g = bracket u g f := by
  unfold bracket
  exact integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)

theorem energy_nonneg (u f : Space d → ℝ) : 0 ≤ energy u f :=
  integral_nonneg fun _ => mul_self_nonneg _

theorem energy_neg (u f : Space d → ℝ) :
    energy u (fun x => -f x) = energy u f := by simp [energy,bracket]

theorem energy_eq (u f : Space d → ℝ) :
    energy u f = ∫ x, (f x)^2 ∂law u := by simp [energy,bracket,pow_two]

theorem cs (hf : MemLp f 2 (law u)) (hg : MemLp g 2 (law u)) :
    (bracket u f g)^2 ≤ energy u f * energy u g := by
  unfold energy
  rw [bracket_inner hf hg,bracket_inner hf hf,bracket_inner hg hg,pow_two]
  exact real_inner_mul_inner_self_le _ _

theorem mean_energy (hf : MemLp f 2 (law u)) :
    Mean (law u) (energy u f) (fun x => (f x)^2) :=
  ⟨(memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mp hf, (energy_eq _ _).symm⟩

structure Regular (u : Space d → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ u
  velocity : ∀ i, MemLp (fun x : Space d => x i) 2 (law u)
  score : ∀ i, MemLp (D i u) 2 (law u)
  hess : ∀ i j, MemLp (D i (D j u)) 2 (law u)
  spin : ∀ i j, MemLp (rot i j u) 2 (law u)
  grad : ∀ i j k, MemLp (D k (rot i j u)) 2 (law u)
  second : ∀ i j k l, MemLp (rot i j (rot k l u)) 2 (law u)

theorem spin_D (i j k : Fin d) (hu : ContDiff ℝ ∞ u) (x : Space d) :
    rot i j (D k u) x = D k (rot i j u) x -
      (if k = i then 1 else 0 : ℝ) * D j u x + (if k = j then 1 else 0 : ℝ)*D i u x := by
  rw [D_rot i j k x hu]
  ring

theorem rot_flip (i j : Fin d) (f : Space d → ℝ) :
    rot j i f = fun x => -rot i j f x := by
  funext x
  unfold rot
  ring

theorem same_rot (i : Fin d) (f : Space d → ℝ) : rot i i f = fun _ => 0 := by
  funext x
  simp [rot]

namespace Regular
variable [IsProbabilityMeasure (law u)] (h : Regular u) (i j k l : Fin d)
include h

theorem p_sq : MemLp (fun x => (D i u x)^2) 2 (law u) :=
  (Direction.shift i).square_memLp h.smooth (h.score i) (h.hess i i)

theorem F_sq : MemLp (fun x => (rot i j u x)^2) 2 (law u) :=
  (Direction.spin i j).square_memLp h.smooth (h.spin i j) (h.second i j i j)

theorem pp : MemLp (fun x => D i u x * D j u x) 2 (law u) :=
  sq_mem_pair (h.p_sq i) (h.p_sq j)
    (((smooth_D i h.smooth).continuous.mul (smooth_D j h.smooth).continuous).aestronglyMeasurable)

theorem pF : MemLp (fun x => D k u x * rot i j u x) 2 (law u) :=
  sq_mem_pair (h.p_sq k) (h.F_sq i j)
    (((smooth_D k h.smooth).continuous.mul (smooth_rot i j h.smooth).continuous).aestronglyMeasurable)

theorem FF : MemLp (fun x => rot i j u x * rot k l u x) 2 (law u) :=
  sq_mem_pair (h.F_sq i j) (h.F_sq k l)
    (((smooth_rot i j h.smooth).continuous.mul
      (smooth_rot k l h.smooth).continuous).aestronglyMeasurable)

theorem vp : bracket u (fun x => x i) (D i u) + 1 = 0 := by
  have hv := h.velocity i
  apply ((mean_pair hv (h.score i)).add (Mean.const 1)).cancelled h.smooth
    (cartesian i h.smooth (by fun_prop) (hv.integrable (by norm_num)))
  intro x
  simp only [D_coord, ite_true]
  ring

theorem cramer : 1 ≤ temp u i * info u i := by
  have he := cs (h.velocity i) (h.score i)
  rw [show bracket u (fun x => x i) (D i u) = -1 by linarith only [h.vp i]] at he
  norm_num at he
  exact he

theorem temp_pos : 0 < temp u i := by
  have ht : 0 ≤ temp u i := energy_nonneg _ _
  rcases ht.eq_or_lt with h₀|h₀
  · have hc := h.cramer i
    rw [← h₀,zero_mul] at hc
    linarith
  · exact h₀

theorem info_lower : 1 / temp u i ≤ info u i := by
  rw [div_le_iff₀ (h.temp_pos i),mul_comm]
  exact h.cramer i

theorem mean_hess :
    bracket u (fun _ => 1) (D i (D i u)) + info u i = 0 := by
  apply ((mean_pair (memLp_const 1) (h.hess i i)).add
    (mean_pair (h.score i) (h.score i))).cancelled h.smooth
    (cartesian i h.smooth (smooth_D i h.smooth) ((h.score i).integrable (by norm_num)))
  intro x
  ring

theorem hess_lower : info u i ^ 2 ≤ energy u (D i (D i u)) := by
  have hc := cs (memLp_const 1) (h.hess i i)
  have h1 : energy u (fun _ => 1) = 1 := by simp [energy,bracket]
  rw [h1,one_mul,show bracket u (fun _ => 1) (D i (D i u)) = -info u i by
    linarith only [h.mean_hess i],neg_sq] at hc
  exact hc

theorem mean_spin :
    bracket u (fun _ => 1) (rot i j (rot i j u)) + energy u (rot i j u) = 0 := by
  apply ((mean_pair (memLp_const 1) (h.second i j i j)).add
    (mean_pair (h.spin i j) (h.spin i j))).cancelled h.smooth
    (rotation i j h.smooth (smooth_rot i j h.smooth))
  intro x
  ring

theorem cross_left :
    bracket u (D j u) (D i (rot i j u)) + bracket u (rot i j u) (D i (D j u)) +
      bracket u (rot i j u) (fun x => D i u x * D j u x) = 0 := by
  apply (((mean_pair (h.score j) (h.grad i j i)).add
    (mean_pair (h.spin i j) (h.hess i j))).add
    (mean_pair (h.spin i j) (h.pp i j))).cancelled h.smooth
    (cartesian i h.smooth ((smooth_D j h.smooth).mul (smooth_rot i j h.smooth))
      ((h.pF i j j).integrable (by norm_num)))
  intro x
  rw [D_mul i x (smooth_D j h.smooth) (smooth_rot i j h.smooth)]
  ring

theorem cross_right :
    bracket u (D i u) (D j (rot i j u)) + bracket u (rot i j u) (D i (D j u)) +
      bracket u (rot i j u) (fun x => D i u x * D j u x) = 0 := by
  apply (((mean_pair (h.score i) (h.grad i j j)).add
    (mean_pair (h.spin i j) (h.hess i j))).add
    (mean_pair (h.spin i j) (h.pp i j))).cancelled h.smooth
    (cartesian j h.smooth ((smooth_D i h.smooth).mul (smooth_rot i j h.smooth))
      ((h.pF i j i).integrable (by norm_num)))
  intro x
  rw [D_mul j x (smooth_D i h.smooth) (smooth_rot i j h.smooth),D_comm j i x h.smooth]
  ring

theorem cross_spin :
    bracket u (D j u) (D i (rot i j u)) + bracket u (D i u) (D j (rot i j u)) +
      info u i - info u j + bracket u (rot i j u) (fun x => D i u x * D j u x) = 0 := by
  apply (((((mean_pair (h.score j) (h.grad i j i)).add
    (mean_pair (h.score i) (h.grad i j j))).add
    (mean_pair (h.score i) (h.score i))).sub
    (mean_pair (h.score j) (h.score j))).add
    (mean_pair (h.spin i j) (h.pp i j))).cancelled h.smooth
    (rotation i j h.smooth ((smooth_D i h.smooth).mul (smooth_D j h.smooth)))
  intro x
  rw [rot_mul i j x (smooth_D i h.smooth) (smooth_D j h.smooth),
    spin_D i j i h.smooth x,spin_D i j j h.smooth x]
  by_cases hij : i = j
  · subst j
    simp
    ring
  · simp [hij,Ne.symm hij]
    ring

/-- Both equalities of (7), including the trivial diagonal. -/
theorem identity_seven :
    bracket u (D j u) (D i (rot i j u)) =
        bracket u (rot i j u) (D i (D j u)) - (info u i-info u j) ∧
    bracket u (D i u) (D j (rot i j u)) =
        bracket u (rot i j u) (D i (D j u)) - (info u i-info u j) := by
  constructor <;> linarith only [h.cross_left i j,h.cross_right i j,h.cross_spin i j]

end Regular
end
end Landau.Velocity
