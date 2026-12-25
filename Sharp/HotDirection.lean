module
public import Sharp.SpectralCap
public import Sharp.Reduction
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval
open Landau.Dynamics
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {d : ℕ} {ν : Curve d} {t r l K : ℝ}



theorem opposite_edge (M : Space d) (hm : ∑ i, M i = (d:ℝ))
    (h₀ : ∀ i, 1-r ≤ M i) (i : Fin d) : M i ≤ 1 + order d * r := by
  have he := Finset.single_le_sum (s := Finset.univ) (f := fun j => M j - (1-r))
    (fun j _ => sub_nonneg.mpr (h₀ j)) (Finset.mem_univ i)
  rw [Finset.sum_sub_distrib,hm,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul] at he
  unfold order
  linarith only [he]

def tempCutoff (d : ℕ) : ℝ := 1 + 2 * (order d)^2 / (7*(d:ℝ)^2)

/-- An explicit covariance range on which the proposed constant works
at every positive time, also for singular measures. -/
theorem near_isotropic_cap (hv : MomentFlow ν) (ht : 0 < t)
    (hT : ∀ i, diagonal (ν 0) i ≤ tempCutoff d) :
    ScaledD ν t ≤ (d:ℝ)+1 := by
  have hd := hv.dim
  have hq := order_pos hd
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hp : (0:ℝ) < d := by linarith
  let b := 2*order d/(7*(d:ℝ)^2)
  have hb : 0 ≤ b := by unfold b; positivity
  have hb' : b ≤ 1/4 := by
    unfold b
    field_simp
    unfold order
    nlinarith
  have hK : 1/(d:ℝ) ≤ 1 := (div_le_iff₀ hp).mpr (by linarith)
  have h₀ (i) : 1-b ≤ diffusivity (ν 0) i := by
    rw [diffusivity,le_div_iff₀ hq]
    have hh : tempCutoff d = 1 + b*order d := by
      unfold tempCutoff b
      field_simp
    have h₁ := hT i
    rw [hh] at h₁
    have eq : order d = (d:ℝ)-1 := rfl
    linarith only [eq,h₁]
  have h₁ := opposite_edge _ ((hv.normal 0 le_rfl).sum_diffusivity hd) h₀
  have he : 3*(d:ℝ)*b + (b+order d*b)/2 ≤ order d*(1/(d:ℝ)) := by
    apply le_of_eq
    unfold b order
    field_simp
    ring
  have h := spectral_cap hv ht hb (by linarith) (mul_nonneg hq.le hb) (by positivity)
    (by linarith) he h₀ h₁
  rwa [mul_one_div,div_self hp.ne'] at h

/-- An exact equivalence. Neither the time interval nor the constant
changes. All other covariance classes are covered by near_isotropic_cap. -/
theorem hot_direction_iff [NeZero d] (hd : 2 ≤ d) (E : Experiment d) :
    Twin.bestConstant d = (d:ℝ)+1 ↔
      ∀ ρ : Measure (Space d), Standard ρ → BoundedStart ρ →
        (∃ i, tempCutoff d < diagonal ρ i) →
          ∀ t, 0 < t → ScaledD (E.pathLaw ρ) t ≤ (d:ℝ)+1 := by
  rw [realization_iff hd (local_weights d) E]
  constructor
  · exact fun h ρ hs hb _ => h ρ hs hb
  intro h ρ hs hb τ hτ
  by_cases hx : ∃ i, tempCutoff d < diagonal ρ i
  · exact h ρ hs hb hx τ hτ
  have := hs.prob
  obtain ⟨hv,he⟩ := E.velocity_solution hs hd
  apply near_isotropic_cap hv hτ
  rw [he]
  push Not at hx
  exact hx

#print axioms near_isotropic_cap
#print axioms hot_direction_iff
end
end Landau.Sharp
