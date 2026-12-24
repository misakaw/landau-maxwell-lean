module

public import Landau.VelocitySphere

@[expose] public section

/-!
# The higher-dimensional plane reduction for a genuine density

Formulas use all ordered pairs with the factor 1/2. The functional phi
below is (5), before dropping any transverse derivative. The equality
with the coordinate estimate keeps track of that loss explicitly.
-/

namespace Landau.Velocity
open MeasureTheory Angular Coordinate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000

variable {d : ℕ} (u : Space d → ℝ) (M : Fin d → ℝ) (q : ℝ)

def diffusion (i : Fin d) := ((d:ℝ)-temp u i)/((d:ℝ)-1)
def diagonalEnergy (i j : Fin d) := energy u (D i (D j u))
def planeGradient (i j k : Fin d) := energy u (D k (rot i j u))
def coupling (i j : Fin d) := bracket u (rot i j u) (D i (D j u))
def costGrad (i j : Fin d) := ∑ k, M k*planeGradient u i j k
def usedGrad (i j : Fin d) := M i*planeGradient u i j i + M j*planeGradient u i j j
def crossCost (i j : Fin d) := (M i-M j)*(info u i-info u j-coupling u i j)
def bCoef (i : Fin d) := (6*(d:ℝ)-(4*(d:ℝ)+2)*M i)/q

def fisher := Rotation.vMean u / q + ∑ i, M i * info u i
def production := fisher u M q - (d:ℝ)

def phi : ℝ :=
  (∑ i, bCoef M q i * info u i) - 2/q^2 * Rotation.nMean u -
  4/q * half (costGrad u M) - 2 * (∑ i, ∑ j, M i*M j*diagonalEnergy u i j) -
  4/q * half (crossCost u M)

def offHess (i j : Fin d) := if i = j then 0 else diagonalEnergy u i j

def asSlice : Slice d where
  M := M
  I := info u
  diag := fun i => diagonalEnergy u i i
  grad := fun i j => planeGradient u i j i
  off := offHess u
  mixed := coupling u
  tau := fun i j => energy u (rot i j u)
  K := 2/q^2 * Rotation.nMean u
  loss := 4/q * half (fun i j => costGrad u M i j - usedGrad u M i j)

theorem D_neg (f : Space d → ℝ) (i : Fin d) :
    D i (fun x => -f x) = fun x => - D i f x := by
  funext x
  simp [D]

theorem grad_flip (i j k : Fin d) : planeGradient u j i k = planeGradient u i j k := by
  unfold planeGradient
  rw [rot_flip i j,D_neg,energy_neg]

theorem plane_zero (i k : Fin d) : planeGradient u i i k = 0 := by
  unfold planeGradient
  rw [same_rot]
  simp [D,energy,bracket]

theorem slice_J : (asSlice u M q).J q = Rotation.vMean u/q := by
  dsimp [Slice.J,asSlice,Rotation.vMean,half]
  rw [div_div]

theorem slice_D : (asSlice u M q).D q = production u M q := by
  unfold Slice.D production fisher
  rw [slice_J]
  simp [Slice.x,asSlice,Finset.sum_sub_distrib]
  ring

theorem split_hess : (∑ i, ∑ j, M i*M j*diagonalEnergy u i j) =
    (∑ i, M i^2*diagonalEnergy u i i) + 2*half (fun i j => M i*M j*offHess u i j) := by
  have hs (i j : Fin d) : M i*M j*diagonalEnergy u i j =
      (if i = j then M i^2*diagonalEnergy u i i else 0) + M i*M j*offHess u i j := by
    by_cases h : i = j
    · subst j
      simp [offHess,pow_two]
    · simp [offHess,h]
  have he (i : Fin d) : (∑ j, M i*M j*diagonalEnergy u i j) =
      M i^2*diagonalEnergy u i i + ∑ j, M i*M j*offHess u i j := by
    simp_rw [hs i]
    simp [Finset.sum_add_distrib]
  simp_rw [he]
  rw [Finset.sum_add_distrib]
  unfold half
  ring

theorem slice_phi : (asSlice u M q).phi q = phi u M q := by
  have he (i j : Fin d) : (asSlice u M q).cost q i j =
      -(4/q)*usedGrad u M i j - 4*(M i*M j*offHess u i j) - 4/q * crossCost u M i j := by
    dsimp [asSlice,Slice.cost,planeCost,usedGrad,crossCost]
    rw [grad_flip u i j j]
    ring
  unfold Slice.phi phi
  rw [show (∑ i, ∑ j, (asSlice u M q).cost q i j)/2 =
      half (fun i j => (asSlice u M q).cost q i j) by rfl]
  simp_rw [he]
  rw [half_sub,half_sub,half_mul,half_mul,half_mul,split_hess]
  dsimp [asSlice,Slice.b,bCoef]
  rw [half_sub,Finset.sum_sub_distrib]
  simp only [mul_assoc (2:ℝ),← Finset.mul_sum]
  ring

variable {u M q}

theorem loss_nonneg (u : Space d → ℝ) (hp : ∀ i, 0 < M i) (hq : 0 < q) :
    0 ≤ (asSlice u M q).loss := by
  apply mul_nonneg (by positivity)
  apply div_nonneg _ (by norm_num)
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sub_nonneg.mpr ?_
  have hn (k : Fin d) : 0 ≤ M k * planeGradient u i j k :=
    mul_nonneg (hp k).le (energy_nonneg _ _)
  by_cases h : i = j
  · subst j
    simp [usedGrad,costGrad,plane_zero]
  · have h₁ := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k => M k*planeGradient u i j k)
      (Finset.subset_univ ({i,j} : Finset (Fin d))) (fun k _ _ => hn k)
    rwa [Finset.sum_pair h] at h₁

namespace Regular
variable [IsProbabilityMeasure (law u)] (h : Regular u)
include h

theorem plane_bounds (i j : Fin d) :
    PlaneBounds (info u i) (info u j) (planeGradient u i j i) (planeGradient u j i j)
      (offHess u i j) (coupling u i j) (energy u (rot i j u)) := by
  rw [grad_flip u i j j]
  refine ⟨energy_nonneg _ _,energy_nonneg _ _,?_,energy_nonneg _ _,?_,?_,?_⟩
  · unfold offHess
    split
    · exact le_rfl
    · exact energy_nonneg _ _
  · have hc := cs (h.score j) (h.grad i j i)
    rw [(h.identity_seven i j).1,mul_comm] at hc
    rw [sub_sq_comm]
    exact hc
  · have hc := cs (h.score i) (h.grad i j j)
    rw [(h.identity_seven i j).2,mul_comm] at hc
    rw [sub_sq_comm]
    exact hc
  · by_cases hij : i = j
    · subst j
      simp [offHess,coupling,same_rot,bracket]
    · have hc := cs (h.spin i j) (h.hess i j)
      rw [mul_comm] at hc
      simp only [offHess,hij,ite_false]
      exact hc

theorem controls (hm : ∑ i, M i = (d:ℝ)) (hp : ∀ i, 0 < M i) (hq : 0 < q) :
    (asSlice u M q).Controls := by
  exact ⟨hm,hp,fun _ => energy_nonneg _ _, h.hess_lower,
    loss_nonneg _ hp hq,h.plane_bounds⟩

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

omit h [IsProbabilityMeasure (law u)] in
theorem diffusion_sum (hd : 2 ≤ d) (ht : ∑ i, temp u i = (d:ℝ)) :
    ∑ i, diffusion u i = (d:ℝ) := by
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hq : 0 < (d:ℝ)-1 := by linarith
  simp only [diffusion,div_eq_mul_inv,← Finset.sum_mul,Finset.sum_sub_distrib,ht,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp

omit h [IsProbabilityMeasure (law u)] in
theorem temp_eq (hd : 2 ≤ d) (u : Space d → ℝ) (i : Fin d) :
    temp u i = (d:ℝ) - ((d:ℝ)-1)*diffusion u i := by
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hq : 0 < (d:ℝ)-1 := by linarith
  unfold diffusion
  field_simp
  ring

theorem ten_of_density (hd : 3 ≤ d) (ht : ∑ i, temp u i = (d:ℝ)) :
    let q := (d:ℝ)-1
    let M := diffusion u
    phi u M q + 2 * production u M q + Coordinate.k q/8*(Rotation.vMean u/q)^2 ≤
    -2*(∑ i,(M i * info u i - 1)^2) +
    4*((d:ℝ)/q)*(∑ i, ((1-M i)/M i) * (M i * info u i)) +
    9/(16*q) * pricedRows M (info u) +
    ((d:ℝ)*imbalance M)^2/(56*q^2*Coordinate.k q) := by
  have hd₂ : 2 ≤ d := by omega
  have hd' : (3:ℝ) ≤ d := by exact_mod_cast hd
  have hq : 2 ≤ (d:ℝ)-1 := by linarith
  have hc := h.controls (diffusion_sum hd₂ ht) (h.diffusion_pos hd₂ ht)
    (show 0 < (d:ℝ)-1 by linarith)
  have hK := Rotation.spherical_estimate h hd
  have h₀ := Slice.estimate_ten hc hq rfl (by rw [slice_J]; exact hK)
  rw [slice_phi,slice_D,slice_J] at h₀
  exact h₀

end Regular
end
end Landau.Velocity
