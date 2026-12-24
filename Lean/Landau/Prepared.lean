module

public import Landau.Balance

@[expose] public section

/-!
# Regularity before and after controlling the angular loss

Prepared does not require any L² estimate on two rotations. Such an
estimate follows almost everywhere in time from the balance law.
-/

namespace Landau.Velocity
open MeasureTheory Angular
open scoped ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {u : Space d → ℝ}

structure Prepared (u : Space d → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ u
  velocity : ∀ i, MemLp (fun x : Space d => x i) 2 (law u)
  score : ∀ i, MemLp (D i u) 2 (law u)
  hess : ∀ i j, MemLp (D i (D j u)) 2 (law u)
  spin : ∀ i j, MemLp (rot i j u) 2 (law u)
  grad : ∀ i j k, MemLp (D k (rot i j u)) 2 (law u)

theorem half_nonnegative {A : Arr d} (h : ∀ i j, 0 ≤ A i j) : 0 ≤ half A :=
  div_nonneg (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => h i j)
    (by norm_num)

theorem half_entry {A : Arr d} (h : ∀ i j, 0 ≤ A i j) (i j : Fin d) :
    A i j ≤ 2 * half A := by
  have h₀ := Finset.single_le_sum (f := A i) (fun j _ => h i j) (Finset.mem_univ j)
  have h₁ := Finset.single_le_sum (f := fun i => ∑ j, A i j)
    (fun i _ => Finset.sum_nonneg fun j _ => h i j) (Finset.mem_univ i)
  unfold half
  linarith only [h₀,h₁]

theorem second_le_loss (i j k l : Fin d) (x : Space d) {q : ℝ} (hq : 0 < q) :
    (rot i j (rot k l u) x)^2 ≤ 2*q^2 * angularSource q u x := by
  let S := fun k l i j => (rot i j (rot k l u) x)^2
  have hp (k l i j : Fin d) : 0 ≤ S k l i j := sq_nonneg _
  have h₁ := half_entry (hp k l) i j
  have h₂ := half_entry (fun k l => half_nonnegative (hp k l)) k l
  have he : 2*q^2 * angularSource q u x = 4 * Rotation.N u x := by
    unfold angularSource
    field_simp
    ring
  rw [he]
  change S k l i j ≤ 4 * half (fun k l => half (S k l))
  linarith only [h₁,h₂]

namespace Prepared
variable (h : Prepared u)
include h

theorem upgrade {q : ℝ} (hq : 0 < q)
    (hi : Integrable (fun x => Real.exp (u x)*angularSource q u x)) : Regular u := by
  refine ⟨h.smooth,h.velocity,h.score,h.hess,h.spin,h.grad,?_⟩
  intro i j k l
  have hc := (smooth_rot i j (smooth_rot k l h.smooth)).continuous
  apply (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr
  have ht := ((law_integrable h.smooth).mpr hi).const_mul (2*q^2)
  apply ht.mono' (hc.pow 2).aestronglyMeasurable
  exact ae_of_all _ fun x => by
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact second_le_loss i j k l x hq

variable (M : Fin d → ℝ) (q : ℝ)
theorem mean_gamma : Mean (law u) (fisher u M q) (gamma (weights M q) u) := by
  have hc := Mean.univ (fun k => (mean_energy (h.score k)).scale (M k))
  have hv : Mean (law u) (Rotation.vMean u) (Rotation.V u) :=
    mean_half fun i j => mean_energy (h.spin i j)
  have hr := hv.scale (1/q)
  have he : gamma (weights M q) u = fun x =>
      (∑ k, M k*(D k u x)^2) + (1/q)*Rotation.V u x := by
    funext x
    unfold gamma carré
    rw [sum_weights]
    simp only [Rotation.V,pow_two,X,direction,Direction.act]
  rw [he]
  refine (hc.add hr).change_value ?_
  unfold fisher info
  ring

theorem mean_localEnergy :
    Mean volume (fisher u M q) (localEnergy (weights M q) u) :=
  (h.mean_gamma M q).to_volume h.smooth.continuous


variable [IsProbabilityMeasure (law u)] (i : Fin d)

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


theorem diffusion_pos (hd : 2 ≤ d) (ht : ∑ i, temp u i = (d:ℝ)) (i : Fin d) :
    0 < diffusion u i := by
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hj : ∃ j : Fin d, i ≠ j := by
    by_cases hh : i.val = 0
    · exact ⟨⟨1,by omega⟩,by simp [Fin.ext_iff,hh]⟩
    · exact ⟨⟨0,by omega⟩,by simp [Fin.ext_iff,hh]⟩
  obtain ⟨j,hij⟩ := hj
  have hs := Finset.sum_le_sum_of_subset_of_nonneg (f := temp u)
    (Finset.subset_univ ({i,j} : Finset (Fin d))) (fun k _ _ => (h.temp_pos k).le)
  rw [Finset.sum_pair hij,ht] at hs
  exact div_pos (by linarith [h.temp_pos j]) (by linarith)

theorem production_nonneg
    (hd : 2 ≤ d) (ht : ∑ i, temp u i = (d:ℝ)) :
    0 ≤ production u (diffusion u) ((d:ℝ)-1) := by
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hq : 0 < (d:ℝ)-1 := by linarith
  have h₀ (i : Fin d) :
      ((d:ℝ)*(1/temp u i)-1)*((d:ℝ)-1)⁻¹ ≤ diffusion u i * info u i := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.info_lower i) (h.diffusion_pos hd ht i).le)
    have := h.temp_pos i
    unfold diffusion
    field_simp
    exact le_rfl
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ => h₀ i
  rw [← Finset.sum_mul,Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hs
  have h₁ := mul_le_mul_of_nonneg_left (reciprocal_trace (temp u) h.temp_pos ht)
    (by positivity : (0:ℝ) ≤ d)
  have h₂ : (d:ℝ) ≤ ((d:ℝ)*(∑ i, 1/temp u i) - d)*((d:ℝ)-1)⁻¹ := by
    rw [← div_eq_mul_inv,le_div_iff₀ hq]
    linarith only [h₁]
  unfold production fisher
  exact sub_nonneg.mpr (le_add_of_nonneg_of_le (div_nonneg rotation_nonneg hq.le) (h₂.trans hs))

end Prepared
end
end Landau.Velocity
