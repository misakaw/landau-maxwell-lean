module
public import Sharp.Arc28Calculus
public import Sharp.Arc28Moving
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


open AngleMix TiltMixed

/-- Required component integrals at fixed positive x. -/
structure IntegrableTerms (N : ℕ) (y : ℝ) : Prop where
  first : ∀ x ∈ Ioo (0:ℝ) (3/25), ∀ l u,
    Integrable (firstTerm (weight N) (pathDensity N y x l u) (crossDot N x) (pathScore N y x l u) x)
  second : ∀ x ∈ Ioo (0:ℝ) (3/25), ∀ l u,
    Integrable (secondTerm (weight N) (pathDensity N y x l u) (cross N x)
      (pathScore N y x l u) (pathTime N y x l u) x)
  third : ∀ x ∈ Ioo (0:ℝ) (3/25), ∀ l u,
    Integrable (thirdTerm (weight N) (pathDensity N y x l u) (cross N x)
      (pathScore N y x l u) (pathTime N y x l u) x)

def GaussianIntegrals : Prop :=
  ∀ P : Sym, P.Pos → ∀ (Y m : Point2) (B : Sym),
    Evaluates volume (P.normal Y) (fun X => P.score Y X 0) (fun X => P.score Y X 1)
      (fun X => X 1) (P.logSpeed B Y m) (gaussianValues P B Y m)

variable {m N : ℕ} {D : ℝ} {p₀ A Z : Fin m → ℝ}

theorem paths_positive (hx : x ∈ Ioc (0:ℝ) (3/25)) (hy : y ∈ Icc (0:ℝ) (3/5))
    (hn : 0 < N) (l u : ℝ) (X : Point2) :
    Positive (weight N) (pathDensity N y x l u x) X := by
  have hp := warp_proper hx hx hy hn
  exact ⟨fun i => mul_nonneg (hp.nonneg i) ((hp.pos i).normal_pos _ _).le,
    hp.lower (pathMean N x l u x) X⟩

theorem mixed_budget (hx : x ∈ Ioo (0:ℝ) (3/25)) (hy : y ∈ Icc (0:ℝ) (3/5))
    (hn : 0 < N) (hb : b ∈ Icc (0:ℝ) 1)
    (hl : Labels p₀ A Z D y) (hd : D ≤ 2-x*y) (ht : IntegrableTerms N y)
    (he : GaussianIntegrals) :
    Estimate x y b (slopeX p₀ A Z N y x b) (endMeans N y x) := by
  have hh := Ioo_subset_Ioc_self hx
  apply estimate_mixture (μ₀:=volume) (R:=fun k => pathDensity N y x (A k) (b*Z k))
    (S:=fun k => pathScore N y x (A k) (b*Z k)) (T:=fun k => pathTime N y x (A k) (b*Z k))
    hx.1.le hy.1 hb hd (fun i => (weight_pos N i).le) hl (path_rotation hh hn y)
    (readings_control hh hy hn)
  · exact fun k => Eventually.of_forall (paths_positive hh hy hn _ _)
  · exact fun k => ht.first x hx _ _
  · exact fun k => ht.second x hx _ _
  · exact fun k => ht.third x hx _ _
  intro k i
  rw [← path_statistics hh hy hn]
  exact he _ ((warp_proper hh hh hy hn).pos i) _ _ _

theorem rectangle_approx (ha : 0 < a) (hx : x < 3/25) (hy : y ∈ Ioc (0:ℝ) (3/5))
    (hb : b ∈ Ico (0:ℝ) 1) (hl : Labels p₀ A Z D y) (hd : D ≤ 2-x*y)
    (hf : ∀ N, 0 < N → Differentiates N y)
    (ht : ∀ N, 0 < N → IntegrableTerms N y) (he : GaussianIntegrals)
    {J : ℝ} (hj : Tendsto (fun n => TiltMixed.increment (total p₀ A Z (n+1) y) a x b)
      atTop (𝓝 J)) : Approximation a x b y J := by
  have hy' := Ioc_subset_Icc_self hy
  apply from_moments (F:=fun n => total p₀ A Z (n+1) y) (G:=fun n => slopeB p₀ A Z (n+1) y)
    (K:=fun n => slopeX p₀ A Z (n+1) y) ha.le hx.le hy hb.1
    (fun n => (hf _ (Nat.succ_pos n)).rectangle hy' (Nat.succ_pos n) ha hx _ _ _ _) hj
    (converges ha hx.le hy')
  intro n r hr v hv
  have hi : r ∈ Ioo (0:ℝ) (3/25) := ⟨ha.trans hr.1,hr.2.trans hx⟩
  exact mixed_budget hi hy' (Nat.succ_pos n) ⟨hb.1.trans hv.1.le,hv.2.le⟩ hl
    (hd.trans (sub_le_sub_left (mul_le_mul_of_nonneg_right hr.2.le hy.1.le) _))
    (ht _ (Nat.succ_pos n)) he

#print axioms mixed_budget
#print axioms rectangle_approx

end Arc

end
end Landau.Sharp
