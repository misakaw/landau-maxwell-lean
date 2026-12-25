module
public import Sharp.Profile
public import Sharp.Dominance
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval
open Landau.Dynamics
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000


variable {d : ℕ} {ν : Curve d} {t a b : ℝ}

variable {δ A B : ℝ}


theorem min_zero (hv : MomentFlow ν) : MinDiffusion (ν 0) 0 :=
  ⟨le_rfl,zero_le_one,(hv.normal 0 le_rfl).diffusivity_nonneg hv.dim⟩

theorem min_of_lower (hv : MomentFlow ν) (hp : 0 ≤ δ)
    (hδ : ∀ i, δ ≤ diffusivity (ν 0) i) : MinDiffusion (ν 0) δ := by
  have hd₀ : (0:ℝ) < d := by exact_mod_cast (show 0 < d by have := hv.dim;omega)
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ => hδ i
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    (hv.normal 0 le_rfl).sum_diffusivity hv.dim] at hs
  exact ⟨hp,le_of_mul_le_mul_left (by rwa [mul_one]) hd₀,hδ⟩

theorem uniform_late (hv : MomentFlow ν) (ha : uniformTime ≤ a) (hab : a ≤ b) :
    scale b * (ScaledD ν b - ((d:ℝ)+1)) ≤ scale a * (ScaledD ν a - ((d:ℝ)+1)) :=
  uniform_late_of_axes hv le_rfl (physical_axes hv (min_zero hv)) ha hab

theorem uniform_continue (hv : MomentFlow ν) (ha : uniformTime ≤ a) (hab : a ≤ b)
    (hc : ScaledD ν a ≤ (d:ℝ)+1) : ScaledD ν b ≤ (d:ℝ)+1 :=
  uniform_continue_of_axes hv le_rfl (physical_axes hv (min_zero hv)) ha hab hc

theorem physical_profile (hv : MomentFlow ν) (ht : 0 < t) (hp : 0 < δ)
    (hδ : ∀ i, δ ≤ diffusivity (ν 0) i) :
    ScaledD ν t ≤ (d:ℝ)+lead d δ*scale t-bend d δ*scale t^2 :=
  profile_from_axes hv ht hp (physical_axes hv (min_of_lower hv hp.le hδ))

theorem physical_all_band (hv : MomentFlow ν) (ht : 0 < t) (hp : 0 < δ)
    (hδ : ∀ i, δ ≤ diffusivity (ν 0) i)
    (he : 9*((d:ℝ)/order d)^2 ≤ 16*δ-(8/3)*δ^2) :
    ScaledD ν t ≤ (d:ℝ)+1 := by
  have hm := min_of_lower hv hp.le hδ
  exact all_from_profile hv ht hp hm.2.1 (physical_axes hv hm) he

theorem physical_first (hv : MomentFlow ν) (ht : 0 < t)
    (hδ : ∀ i, firstWidth d t ≤ diffusivity (ν 0) i) :
    ScaledD ν t ≤ (d:ℝ)+1 := by
  have hm := min_of_lower hv (firstWidth_pos hv.dim ht).le hδ
  exact first_from_profile hv ht le_rfl hm.2.1 (physical_axes hv hm)

theorem physical_onset (hv : MomentFlow ν) (ht : 0 < t)
    (hδ : ∀ i, onset d t ≤ diffusivity (ν 0) i) :
    ScaledD ν t ≤ (d:ℝ)+1 := by
  have hm := min_of_lower hv (onset_pos hv.dim ht).le hδ
  exact early_from_axes hv ht le_rfl (physical_axes hv hm)

#print axioms uniform_late
#print axioms uniform_continue
#print axioms physical_profile
#print axioms physical_all_band
#print axioms physical_first
#print axioms physical_onset

end
end Landau.Sharp
