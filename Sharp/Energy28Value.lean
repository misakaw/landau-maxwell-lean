module
public import Sharp.Energy28Core
public import Sharp.TagProduction
public import Sharp.Poly28Multi
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Dual

open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

variable {n m l : ℕ} {f g : Space d → ℝ} {i j : Fin d}

open scoped RealInnerProductSpace

def byParts (M : Space d) (u f : Scalar d) :=
  tagPairing (law u) id M (tagScore id u) f - workPair (law u) f id id

def terminal (M p : Space d) (r : ℝ) (u f : Scalar d) :=
  (∑ i, (1/p i) * ∫ x, (D i f x)^2 ∂law u) - 2*r * byParts M u f

variable {u : Scalar d} {M p : Space d}

def evaluate (M p : Space d) (r : ℝ) (h : TagFields u) (U : Bundle (law u)) :=
  (∑ i, (1/p i) * ⟪U (.inl i),U (.inl i)⟫) - 2*r *
  ((∑ c, weights M (order d) c *
    ⟪U c, (h.mem (MeasurePreserving.id _) c).toLp _⟫) -
    (∑ i, ⟪U (.inl i),(h.second.velocity i).toLp _⟫))

theorem continuous_eval (M p : Space d) (r : ℝ) (h : TagFields u) :
    Continuous (evaluate M p r h) := by
  have hc (c : Channel d) : Continuous (fun U : Bundle (law u) => U c) :=
    PiLp.continuous_apply _ _ c
  exact (continuous_finsetSum _ (fun i _ => continuous_const.mul
    ((hc (.inl i)).inner (hc (.inl i))))).sub (continuous_const.mul
    ((continuous_finsetSum _ fun c _ => continuous_const.mul ((hc c).inner continuous_const)).sub
      (continuous_finsetSum _ fun i _ => (hc (.inl i)).inner continuous_const)))

theorem evaluate_strip (M p : Space d) (r : ℝ) (h : TagFields u)
    (hm : ∀ c, MemLp (X c f) 2 (law u)) :
    evaluate M p r h (strip hm) = terminal M p r u f := by
  unfold evaluate terminal byParts tagPairing workPair
  congr 1
  · refine Finset.sum_congr rfl fun i _ => congrArg ((1/p i) * ·) ?_
    simp only [sq]
    exact (mean_inner (hm (.inl i)) (hm (.inl i))).value.symm
  refine congrArg (2*r * ·) ?_
  congr 1
  · refine Finset.sum_congr rfl fun c _ => congrArg (_ * ·) ?_
    exact (mean_inner (hm c) (h.mem (MeasurePreserving.id _) c)).value.symm
  exact Finset.sum_congr rfl fun i _ =>
    (mean_inner (hm (.inl i)) (h.second.velocity i)).value.symm

theorem Tails.byParts_poly [IsProbabilityMeasure (law u)] (h : Tails (law u))
    (hu : TagFields u) (M : Space d) (hf : Poly n f) :
    Mean (law u) (byParts M u f) (Velocity.backward M f) := by
  have hi (c : Channel d) := h.lp (hf.channel c)
  have hj (c : Channel d) := h.poly ((hf.channel c).channel c)
  have ha (c : Channel d) : Mean (law u)
      (∫ x, X c f x * tagScore id u c x ∂law u) (X c (X c f)) :=
    ⟨hj c,(hu.test (MeasurePreserving.id _) c (smooth_X c hf.smooth) (hi c) (hj c)).value.symm⟩
  have hb (i : Fin d) : Mean (law u) (∫ x, D i f x*x i ∂law u)
      (fun x => x i * D i f x) :=
    ⟨(hu.second.velocity i).integrable_mul (hi (.inl i)),
      integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)⟩
  exact (Mean.univ (fun c => (ha c).scale (weights M (order d) c))).sub (Mean.univ hb)

theorem Tails.terminal_poly [IsProbabilityMeasure (law u)] (h : Tails (law u))
    (hu : TagFields u) (M p : Space d) (r : ℝ) (hf : Poly n f) :
    (∫ x, budget M p r f x ∂law u) = terminal M p r u f := by
  have hi (i : Fin d) : Mean (law u) (∫ x, (D i f x)^2 ∂law u)
      (fun x => (D i f x)^2) := ⟨h.poly ((hf.dx i).pow 2),rfl⟩
  exact ((Mean.univ (fun i => (hi i).scale (1/p i))).sub
    ((h.byParts_poly hu M hf).scale (2*r))).value

#print axioms continuous_eval
#print axioms evaluate_strip
#print axioms Tails.terminal_poly

end Dual

end
end Landau.Sharp
