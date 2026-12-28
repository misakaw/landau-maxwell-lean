module
public import Sharp.Turn28Start
public import Sharp.Turn28Heat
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

namespace Turn

variable {A : Scheme d} {T : ℝ} {K : ℝ → ℝ} {F : ℝ → Scalar d}

theorem point (h : A.Valid T) (ht : t ∈ Ioc 0 T) (i j : Fin d)
    (r : ℝ) (hf : ContDiff ℝ ∞ f) (x : Space d) :
    0 ≤ r^2 * gap A i j t + residual (A.M t) (A.p t) i j r f x := by
  have hh := turn_price h.dim (h.positive t ht) (h.weights t (Ioc_subset_Icc_self ht)) hf x i j r
  unfold residual gap
  linear_combination hh

theorem along (h : A.Valid T) (hl : Law A.M ν)
    (hv : ∀ t, 0 ≤ t → IsProbabilityMeasure (ν t))
    (hc : Account A ν i j T K) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T)
    (hn : 2 ≤ n) (hf : Running A.M a b (source hn (fun _ => 0)) F) (r : ℝ) :
    control A ν i j K r a (F a) ≤ control A ν i j K r b (F b) := by
  have hh (s : ℝ) (hs : s ∈ Icc a b) :=
    move h ha hb hs (hf.2 s hs) i j r
  have hu : Icc a b ⊆ Ici 0 := fun _ hs => ha.trans hs.1
  apply Scheme.rise (f:=fun t => control A ν i j K r t (F t)) hab
  · intro s hs
    obtain ⟨_,hj,_⟩ := hh s hs
    exact (continuousWithinAt_const.mul ((hc.cont.mono (Icc_subset_Icc ha hb)) s hs)).add
      (hj.mean_cont hl hu hs)
  intro s hs
  have ht : s ∈ Ioo 0 T := ⟨ha.trans_lt hs.1,hs.2.trans_le hb⟩
  have := hv s ht.1.le
  have hs' := Ioo_subset_Icc_self hs
  obtain ⟨v,hv',hle⟩ := hc.rate s ht
  have hg := ((hh s hs').integrate hl hu hs' ht.1).hasDerivAt
    (Icc_mem_nhds hs.1 hs.2)
  refine ⟨_,(hv'.const_mul (r^2)).add hg,?_⟩
  have hz : 0 ≤ ∫ x, r^2*gap A i j s + residual (A.M s) (A.p s) i j r (F s) x ∂ν s :=
    integral_nonneg (point h (Ioo_subset_Ioc_self ht) i j r (hf.1 s).smooth)
  rw [integral_add (integrable_const _)
    (hl.integrable (hh s hs').poly.choose_spec s ht.1.le),
    integral_const,probReal_univ,one_smul] at hz
  exact hz.trans (add_le_add (mul_le_mul_of_nonneg_left hle (sq_nonneg r)) le_rfl)

theorem compare (h : A.Valid T) (ht : 0 ≤ T) (hl : Law A.M ν)
    (hv : ∀ t, 0 ≤ t → IsProbabilityMeasure (ν t)) (hne : i ≠ j)
    (hc : Account A ν i j T K) (r : ℝ) (hf : Poly n f) :
    0 ≤ control A ν i j K r T f := by
  have hn : 2 ≤ max 2 n := le_max_left _ _
  have hh : ∀ g : Unit → Scalar d, (∀ k, Poly (max 2 n) (g k)) →
      0 ≤ control A ν i j K r T (g ()) := by
    refine propagate (Q:=source hn (fun _ => (0 : Space d)))
      (source_cont hn (fun _ => continuousOn_const)) ht h.continuous_M
      (fun s g => 0 ≤ control A ν i j K r s (g ())) ?_ ?_
    · exact fun _ hg => start h ht hl hne hc r (hg ())
    exact fun _ _ ha hab hb _ hg h₀ => h₀.trans (along h hl hv hc ha hab hb hn (hg ()) r)
  exact hh (fun _ => f) (fun _ => hf.mono (le_max_right _ _))

#print axioms compare

end Turn

end Dual

end
end Landau.Sharp
