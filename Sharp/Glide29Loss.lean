module
public import Sharp.Glide29Clip
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Glide
variable {d : ℕ}

open Landau.Velocity.LocalLimit
variable {f g b a p q : Space d → ℝ} {c h t K : ℝ} {k : Fin d}

variable {z : Space d → ℝ} {r s L M : ℝ}

def derivMass (f p : Space d → ℝ) : Space d → ℝ := fun x => f x * p x
def loss (f p z : Space d → ℝ) : Space d → ℝ := fun x => f x * (p x-z x)^2
def quad (f p : Space d → ℝ) : Space d → ℝ := fun x => f x * (p x)^4

structure Bound (U : Space d → ℝ) (L : ℝ) : Prop where
  int : Integrable U
  le : (∫ x, U x) ≤ L

theorem Bound.weaken {U : Space d → ℝ} (hu : Bound U L) (h : L ≤ M) :
    Bound U M := ⟨hu.int,hu.le.trans h⟩

theorem Bound.add {U V : Space d → ℝ} (hu : Bound U L) (hv : Bound V M) :
    Bound (fun x => U x + V x) (L+M) := by
  refine ⟨hu.int.add hv.int,?_⟩
  rw [integral_add hu.int hv.int]
  exact add_le_add hu.le hv.le

theorem Bound.scale {U : Space d → ℝ} (hu : Bound U L) (hr : 0 ≤ r) :
    Bound (fun x => r*U x) (r*L) :=
  ⟨hu.int.const_mul _,by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hu.le hr⟩

theorem Bound.mono {U V : Space d → ℝ} (hu : Bound U L)
    (hv : AEStronglyMeasurable V) (h₀ : ∀ x, 0 ≤ V x) (hle : ∀ x, V x ≤ U x) :
    Bound V L := by
  have hi := hu.int.mono' hv (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs,abs_of_nonneg (h₀ x)]
    exact hle x)
  exact ⟨hi,(integral_mono hi hu.int hle).trans hu.le⟩

theorem gap_bound (hf : Integrable f) (hg : Integrable g) :
    Bound (fun x => |f x - g x|) (gap f g) :=
  ⟨(hf.sub' hg).abs,le_rfl⟩

theorem loss_bound (hK : 0 < K) (hf : Integrable f) (hg : Integrable g)
    (hf₀ : ∀ x, 0 ≤ f x) (hg₀ : ∀ x, 0 ≤ g x)
    (hp : Integrable (derivMass f p)) (hq : Integrable (derivMass g q))
    (hl : AEStronglyMeasurable (loss f p z))
    (he : Bound (loss g q z) s)
    (hx : Bound (quad f p) L) (hz : Bound (quad f z) M) :
    Bound (loss f p z) (s + 4*K*gap (derivMass f p) (derivMass g q) +
      2*K^2*gap f g + 4/K^2*(L+M)) := by
  have h₁ := (gap_bound hp hq).scale (show 0 ≤ 4*K by positivity)
  have h₂ := (gap_bound hf hg).scale (show 0 ≤ 2*K^2 by positivity)
  have h₃ := (hx.add hz).scale (show 0 ≤ 4/K^2 by positivity)
  exact (((he.add h₁).add h₂).add h₃).mono hl
    (fun x => mul_nonneg (hf₀ x) (sq_nonneg _))
    (fun x => truncate hK (hf₀ x) (hg₀ x) _ _ _)

#print axioms loss_bound

end Glide
end
end Landau.Sharp
