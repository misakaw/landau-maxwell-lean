module
public import Sharp.Turn29CenterPhysical
public import Sharp.SplitHeat29ArcClocks
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096

namespace Dual
open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

namespace Turn

namespace Center.Cooling
open Landau.Sharp.Dual.Turn.Frame
variable {d n : ℕ} {x z M p : Space d} {f : Scalar d} {i j k : Fin d}
  {ν : Curve d} {t s a b T r P : ℝ}

theorem direct (hd : 2 ≤ d) (hm : ∀ a, 0 < M a)
    (i j : Fin d) (z L x : Space d) (r : ℝ) (f : Scalar d)
    (hy : (z i*Frame.axis f x j-z j*Frame.axis f x i)^2 ≤ factor z x i j * area f x) :
    0 ≤ slopeAt M L z i j r t f x +
      r^2*(contrast M i j + (4*(1/order d)*Real.exp (-2*t)^2)*factor z x i j) := by
  have he := young (factor_pos hd z x i j) (area_pos f x) hy
    (show (1:ℝ) ∈ Icc (0:ℝ) 1 from ⟨zero_le_one,le_rfl⟩) (r*Real.exp (-2*t))
  have hu := mul_le_mul_of_nonneg_left he (one_div_pos.mpr (order_pos hd)).le
  have hb := heat_one (fun a => (hm a).le) i j f x
  have hH := heat_square (g:=D i (D j f) x) (a:=2*r*(M i-M j)) (hm i) zero_lt_one
  have hk := coercive hd M f x (shifted L f x)
  unfold slopeAt contrast forcing
  linear_combination hu + hk + 2*hb + hH

#print axioms direct

variable {μ : Measure (Space d)}

theorem contrast_bound (hd : 2 ≤ d) (hs : Standard μ)
    (hk : ∀ i, Velocity.diagonal μ i ≤ Velocity.diagonal μ k) (ht : 0 < t) :
    pairs k (contrast (prescribed μ t)) ≤ Real.exp (-2*t)^2*spread d (diffusivity μ k) := by
  rw [spread,← temp_sum hd hs,← both_incidence k (Velocity.diagonal μ)]
  change _ ≤ Real.exp (-2*t)^2*pairs k (fun i j =>
    (4*diffusivity μ k/(d:ℝ))*(Velocity.diagonal μ i+Velocity.diagonal μ j))
  rw [← pairs_scale]
  refine pairs_mono fun i j hij => ?_
  obtain ⟨hi,hj,_⟩ := indices hij
  have hm := matrix_pos hd hs ht i
  have ha := cold_positive hd hs hk hi
  have hR := thermalFactor_pos d t
  have hR' := thermalFactor_le hd ht.le
  have he : prescribed μ t i - prescribed μ t j =
      thermalFactor d t*(diffusivity μ i-diffusivity μ j) := by unfold prescribed;ring
  have hu' : thermalFactor d t ≤ Real.exp (-2*t)^2 := by
    rw [SplitHeat.Arc.equilibrium hd,scale,sub_sub_cancel]
    apply mul_le_of_le_one_right (sq_nonneg _)
    have hj := SplitHeat.BeamModel.j_pos hd
    rw [sq,SplitHeat.Rectangle.decay,← Real.exp_add,Real.exp_le_one_iff]
    nlinarith
  have h₁ : thermalFactor d t^2 * diffusivity μ i ≤ Real.exp (-2*t)^2*prescribed μ t i := by
    have hv : thermalFactor d t*diffusivity μ i ≤ prescribed μ t i := by
      unfold prescribed
      linarith only [hR']
    rw [sq,mul_assoc]
    exact mul_le_mul hu' hv (mul_nonneg hR.le ha.le) (sq_nonneg _)
  have hv : contrast (prescribed μ t) i j ≤
      Real.exp (-2*t)^2*(2*(diffusivity μ i-diffusivity μ j)^2/diffusivity μ i) := by
    rw [contrast,he,← mul_div_assoc,div_le_div_iff₀ (by positivity) ha]
    linear_combination 4*(diffusivity μ i-diffusivity μ j)^2*h₁
  have hu := supplement_small hd hs hk (fun _ => zero_lt_one) hi hj
  have hd' : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have he' : avg (fun _ : Fin d => (1:ℝ)) = 1 := by
    simp [avg,hd'.ne']
  rw [supplement,he'] at hu
  refine hv.trans ?_
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  linear_combination hu/2

#print axioms contrast_bound

theorem rate_lower (hd : 2 ≤ d) (hf : Factors d)
    (hm : ∀ l, 0 < M l) (hD : pairs k (contrast M) ≤ Real.exp (-2*t)^2*b)
    (p z : Space d) (P r T : ℝ) {f : Family d}
    (h : ∀ a, ContDiff ℝ ∞ (f a)) (x : Space d) :
    0 ≤ rate k M p z P r T t f x + Real.exp (-2*t)^2*((P*r)^2*(b + angular k z)) := by
  let R := fun i j => slopeAt M (drift p z i j r T t) z i j (P*r) t (f (i,j)) x
  have hu : 0 ≤ pairs k (fun i j => R i j +
      (P*r)^2*(contrast M i j + (4*(1/order d)*Real.exp (-2*t)^2)*factor z x i j)) :=
    pairs_nonneg fun i j _ => direct hd hm i j z _ x (P*r) _ (hf.1 _ (h (i,j)) z x i j)
  rw [pairs_add,pairs_scale,pairs_add,pairs_scale] at hu
  refine hu.trans (add_le_add le_rfl ?_)
  rw [mul_left_comm (Real.exp (-2*t)^2) _]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [mul_add]
  apply add_le_add hD
  unfold angular
  rw [mul_left_comm (Real.exp (-2*t)^2),← mul_assoc (4*(1/order d)) (Real.exp (-2*t)^2)]
  exact mul_le_mul_of_nonneg_left (hf.2 k z x) (by have := order_pos hd; positivity)

structure Given (M : ℝ → Space d) (ν : Curve d) (k : Fin d) (z : Space d)
    (T B : ℝ) : Prop where
  dim : 2 ≤ d
  frame : Factors d
  law : Law M ν
  prob : ∀ s, 0 ≤ s → IsProbabilityMeasure (ν s)
  initial : ν 0 = Measure.dirac z
  continuous : ∀ i, ContinuousOn (fun s => M s i) (Icc 0 T)
  positive : ∀ s ∈ Ioc 0 T, ∀ i, 0 < M s i
  charge : ∀ s ∈ Ioc 0 T, pairs k (contrast (M s)) ≤ Real.exp (-2*s)^2*B

def duration (t : ℝ) : ℝ := (1-Real.exp (-2*t)^2)/4

theorem duration_deriv (t : ℝ) : HasDerivAt duration (Real.exp (-2*t)^2) t := by
  apply ((((((hasDerivAt_id' t).const_mul (-2)).exp).pow 2).const_sub 1).div_const 4).congr_deriv
  ring

theorem duration_zero : duration 0 = 0 := by norm_num [duration]

def total (ν : Curve d) (k : Fin d) (p z : Space d) (P r T B t : ℝ)
    (f : Family d) :=
  duration t*((P*r)^2*(B+angular k z)) + ∫ x, energy k p z P r T t f x ∂ν t

#print axioms rate_lower
#print axioms duration_deriv


variable {H : ℝ → Space d} {B : ℝ} {F : (Fin d × Fin d) → ℝ → Scalar d}

theorem along (h : Given H ν k z T B) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T)
    (hn : 2 ≤ n) (hf : ∀ w, Running H a b (source hn (fun _ => 0)) (F w))
    (p : Space d) (P r : ℝ) :
    total ν k p z P r T B a (fun w => F w a) ≤
      total ν k p z P r T B b (fun w => F w b) := by
  have hh (s : ℝ) (hs : s ∈ Icc a b) :=
    energy_change (F:=F) (M:=H s) h.dim (fun w => (hf w).2 s hs) k p z P r T
  have hu : Icc a b ⊆ Ici 0 := fun _ hs => ha.trans hs.1
  apply Scheme.rise (f:=fun s => total ν k p z P r T B s (fun w => F w s)) hab
  · intro s hs
    obtain ⟨_,hj,_⟩ := hh s hs
    exact ((duration_deriv s).continuousAt.continuousWithinAt.mul continuousWithinAt_const).add (hj.mean_cont h.law hu hs)
  intro s hs
  have ht : s ∈ Ioc 0 T := ⟨ha.trans_lt hs.1,hs.2.le.trans hb⟩
  have := h.prob s ht.1.le
  have hs' := Ioo_subset_Icc_self hs
  have hg := ((hh s hs').integrate h.law hu hs' ht.1).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
  have hv := (duration_deriv s).mul_const ((P*r)^2*(B+angular k z))
  refine ⟨_,hv.add hg,?_⟩

  have hz : 0 ≤ ∫ x, rate k (H s) p z P r T s (fun w => F w s) x +
      Real.exp (-2*s)^2*((P*r)^2*(B+angular k z)) ∂ν s :=
    integral_nonneg (rate_lower h.dim h.frame (h.positive s ht) (h.charge s ht)
      p z P r T (f:=fun w => F w s) (fun w => ((hf w).1 s).smooth))
  rw [integral_add (h.law.integrable (hh s hs').poly.choose_spec s ht.1.le)
    (integrable_const _),integral_const,probReal_univ,one_smul,add_comm] at hz
  exact hz

theorem family_bound (h : Given H ν k z T B) (ht : 0 ≤ T)
    (p : Space d) (P r : ℝ) {f : Family d} (hf : ∀ w, Poly n (f w)) :
    0 ≤ total ν k p z P r T B T f := by
  have hn : 2 ≤ max 2 n := le_max_left _ _
  refine propagate (Q:=source hn (fun _ => (0 : Space d)))
    (source_cont hn (fun _ => continuousOn_const)) ht h.continuous
    (fun s g => 0 ≤ total ν k p z P r T B s g) ?_ ?_ f
    (fun w => (hf w).mono (le_max_right _ _))
  · intro g _
    rw [total,h.initial,duration_zero,zero_mul,zero_add,integral_dirac]
    exact energy_start k p z P r T g
  exact fun _ _ ha hab hb _ hg h₀ => h₀.trans (along h ha hab hb hn hg p P r)

#print axioms along
#print axioms family_bound

end Center.Cooling
end Turn
end Dual
end
end Landau.Sharp
