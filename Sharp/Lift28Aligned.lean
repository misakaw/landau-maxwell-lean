module
public import Sharp.Lift28Geometry
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Lift

open Landau.Dynamics Landau.Velocity.Atom

theorem quadratic_diagonal {ρ : Measure (Space 3)} (hs : Standard ρ)
    (x : Space 3) :
    (∫ v, (vdot x v)^2 ∂ρ) = ∑ i, x i ^ 2 * Velocity.diagonal ρ i := by
  have hterm (i j : Fin 3) :
      Integrable (fun v : Space 3 => x i * x j * (v i * v j)) ρ := by
    exact (hs.velocity i).integrable_mul (hs.velocity j) |>.const_mul _
  have hrow (i : Fin 3) :
      Integrable (fun v : Space 3 => ∑ j, x i * x j * (v i * v j)) ρ :=
    integrable_finsetSum Finset.univ (fun j _ => hterm i j)
  have hexpand (v : Space 3) : (vdot x v)^2 =
      ∑ i, ∑ j, x i * x j * (v i * v j) := by
    unfold vdot
    rw [pow_two, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [show (fun v : Space 3 => (vdot x v)^2) =
      fun v => ∑ i, ∑ j, x i * x j * (v i * v j) from funext hexpand]
  rw [integral_finsetSum Finset.univ (fun i _ => hrow i)]
  congr 1
  funext i
  rw [integral_finsetSum Finset.univ (fun j _ => hterm i j)]
  rw [show (∑ j, ∫ v, x i * x j * (v i * v j) ∂ρ) =
      ∑ j, x i * x j * Velocity.rawMoment ρ i j from ?_]
  · rw [Finset.sum_eq_single i (fun j _ hji => by
      rw [hs.diagonalized i j (Ne.symm hji)]
      ring) (by simp)]
    simp [Velocity.rawMoment, Velocity.diagonal, pow_two]
  · apply Finset.sum_congr rfl
    intro j hj
    rw [integral_const_mul]
    rfl

theorem quadratic_image {ρ : Measure (Space 3)} (P : Similarity 3)
    (hp : P.offset = 0) (hf : P.factor = 1) (x : Space 3) :
    (∫ v, (vdot x v)^2 ∂ρ) =
      ∫ y, (vdot (P.L x) y)^2 ∂P.image 1 ρ := by
  rw [P.image_integral zero_lt_one]
  simp only [one_mul]
  apply integral_congr_ae
  filter_upwards with v
  have hdot : vdot (P.L x) (P.act v) = vdot x v := by
    calc
      vdot (P.L x) (P.act v) = vdot (P.L x) (P.L v) := by
        rw [Similarity.act, hp, add_zero]
      _ = P.factor * vdot x v := P.dot x v
      _ = vdot x v := by rw [hf, one_mul]
  rw [hdot]

theorem quadratic_frame {ρ : Measure (Space 3)} (P : Similarity 3)
    (hs : Standard (P.image 1 ρ)) (hp : P.offset = 0) (hf : P.factor = 1)
    (x : Space 3) :
    (∫ v, (vdot x v)^2 ∂ρ) =
      ∑ i, (P.L x i)^2 * Velocity.diagonal (P.image 1 ρ) i := by
  rw [quadratic_image P hp hf x, quadratic_diagonal hs]

theorem aligned_on_top {ρ : Measure (Space 3)} (hn : Normalized ρ)
    (P : Similarity 3) (hp : P.offset = 0) (hf : P.factor = 1)
    (hs : Standard (P.image 1 ρ)) {w : Space 3} (hw : Aligned ρ w)
    (hl : Thin.transverse ρ w < 1) (k : Fin 3)
    (hmax : ∀ j, Velocity.diagonal (P.image 1 ρ) j ≤
      Velocity.diagonal (P.image 1 ρ) k) :
    (P.L w k)^2 = 1 ∧ P.L w = (P.L w k) • e k := by
  let D := Velocity.diagonal (P.image 1 ρ)
  let x := P.L w
  have hxnorm : ∑ j, x j ^ 2 = 1 := by
    have h := P.square w
    rw [hf, one_mul, hw.1] at h
    simpa [x, r2] using h
  have haxisnorm (j : Fin 3) : r2 (P.L.symm (e j)) = 1 := by
    have h := P.dot (P.L.symm (e j)) (P.L.symm (e j))
    rw [P.L.apply_symm_apply, hf, one_mul, vdot_self, vdot_self, basis_r2] at h
    exact h.symm
  have hq_axis (j : Fin 3) :
      (∫ v, (vdot (P.L.symm (e j)) v)^2 ∂ρ) = D j := by
    rw [quadratic_frame P hs hp hf]
    simp [D, e]
  have hq_w : (∫ v, (vdot w v)^2 ∂ρ) =
      ∑ j, x j ^ 2 * D j := by
    simpa [x, D] using quadratic_frame P hs hp hf w
  have hq_lower : D k ≤ (∫ v, (vdot w v)^2 ∂ρ) := by
    have hmin := (hw.2 (P.L.symm (e k)) (haxisnorm k))
    have hwtrans := Thin.transverse_eq hn w
    have hktran := Thin.transverse_eq hn (P.L.symm (e k))
    rw [hq_axis k] at hktran
    linarith
  have hq_upper : (∫ v, (vdot w v)^2 ∂ρ) ≤ D k := by
    rw [hq_w]
    calc
      ∑ j, x j ^ 2 * D j ≤ ∑ j, x j ^ 2 * D k :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hmax j) (sq_nonneg _)
      _ = D k := by rw [← Finset.sum_mul, hxnorm, one_mul]
  have hq_eq : (∫ v, (vdot w v)^2 ∂ρ) = D k := le_antisymm hq_upper hq_lower
  have hDlarge : 2 < D k := by
    have ht := Thin.transverse_eq hn w
    rw [ht, hq_eq] at hl
    norm_num at hl
    linarith
  have hterm_nonneg (j : Fin 3) : 0 ≤ x j ^ 2 * (D k - D j) :=
    mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (hmax j))
  have hsum_zero : ∑ j, x j ^ 2 * (D k - D j) = 0 := by
    have hfirst : (∑ j, x j ^ 2 * D k) = D k := by
      rw [← Finset.sum_mul, hxnorm, one_mul]
    have hsecond : (∑ j, x j ^ 2 * D j) = D k := by
      rw [← hq_w, hq_eq]
    calc
      ∑ j, x j ^ 2 * (D k - D j) =
          ∑ j, (x j ^ 2 * D k - x j ^ 2 * D j) := by
        apply Finset.sum_congr rfl
        intro j hj
        ring
      _ = (∑ j, x j ^ 2 * D k) - (∑ j, x j ^ 2 * D j) := by
        rw [Finset.sum_sub_distrib]
      _ = 0 := by rw [hfirst, hsecond]; ring
  have hDstrict (j : Fin 3) (hj : j ≠ k) : D j < D k := by
    have hmem : j ∈ Finset.univ.erase k := by simp [hj]
    have hrest := Finset.single_le_sum (f := fun a => D a)
      (fun a _ => hs.toSecondMoments.diag_nonneg a) hmem
    have hsplit := Finset.add_sum_erase Finset.univ D (Finset.mem_univ k)
    have htrace : ∑ a, D a = 3 := by simpa [D] using hs.trace
    have hpair : D k + D j ≤ 3 := by
      calc
        D k + D j ≤ D k + ∑ a ∈ Finset.univ.erase k, D a := by
          nlinarith [hrest]
        _ = 3 := by rw [hsplit, htrace]
    by_contra hnot
    have hkj : D k ≤ D j := le_of_not_gt hnot
    nlinarith
  have hcoord (j : Fin 3) (hj : j ≠ k) : x j = 0 := by
    have hz := Finset.single_le_sum (f := fun a => x a ^ 2 * (D k - D a))
      (fun a _ => hterm_nonneg a) (Finset.mem_univ j)
    rw [hsum_zero] at hz
    have hterm : x j ^ 2 * (D k - D j) = 0 := le_antisymm hz (hterm_nonneg j)
    have hgap := hDstrict j hj
    have hsquare : x j ^ 2 = 0 := (mul_eq_zero.mp hterm).resolve_right (ne_of_gt (sub_pos.mpr hgap))
    exact sq_eq_zero_iff.mp hsquare
  have hunit : x k ^ 2 = 1 := by
    have hrest : ∑ j ∈ Finset.univ.erase k, x j ^ 2 = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
      simp [hcoord j hjk]
    have hsplit := Finset.add_sum_erase Finset.univ (fun j => x j ^ 2)
      (Finset.mem_univ k)
    have h := hsplit.trans hxnorm
    rw [hrest, add_zero] at h
    exact h
  constructor
  · exact hunit
  · ext j
    by_cases hj : j = k
    · subst j
      simp [e]
    · have hkj : k ≠ j := Ne.symm hj
      calc
        P.L w j = x j := rfl
        _ = 0 := hcoord j hj
        _ = (P.L w k) * (e k j) := by simp [e, hkj]

theorem first_smul_sign {ρ : Measure (Space 3)} (a : ℝ) {w u : Space 3}
    (ha : a ^ 2 = 1) (hw : w = a • u) : first ρ w = first ρ u := by
  unfold first
  apply integral_congr_ae
  filter_upwards with v
  have hdot : vdot w v = a * vdot u v := by
    rw [hw]
    simpa using (vdot_smul u v a 1)
  unfold distance
  rw [hdot, mul_pow, ha, one_mul]

theorem first_unique {ρ : Measure (Space 3)} (hn : Normalized ρ)
    {w u : Space 3} (hw : Aligned ρ w) (hu : Aligned ρ u)
    (hl : Thin.transverse ρ w < 1) : first ρ w = first ρ u := by
  obtain ⟨P, hp, hf, hs⟩ := hn.axes
  let D := Velocity.diagonal (P.image 1 ρ)
  obtain ⟨k, _, hmax⟩ := Finset.exists_max_image Finset.univ D Finset.univ_nonempty
  have hmax' (j : Fin 3) : Velocity.diagonal (P.image 1 ρ) j ≤
      Velocity.diagonal (P.image 1 ρ) k := hmax j (Finset.mem_univ _)
  have hult : Thin.transverse ρ u < 1 := (hu.2 w hw.1).trans_lt hl
  have hwt := aligned_on_top hn P hp hf hs hw hl k hmax'
  have hut := aligned_on_top hn P hp hf hs hu hult k hmax'
  let axis : Space 3 := P.L.symm (e k)
  have hrepw : w = (P.L w k) • axis := by
    apply P.L.injective
    calc
      P.L w = (P.L w k) • e k := hwt.2
      _ = P.L ((P.L w k) • axis) := by simp [axis]
  have hrepu : u = (P.L u k) • axis := by
    apply P.L.injective
    calc
      P.L u = (P.L u k) • e k := hut.2
      _ = P.L ((P.L u k) • axis) := by simp [axis]
  calc
    first ρ w = first ρ axis := first_smul_sign (ρ := ρ) (P.L w k) hwt.1 hrepw
    _ = first ρ u := (first_smul_sign (ρ := ρ) (P.L u k) hut.1 hrepu).symm

theorem top_min_diffusion {ρ : Measure (Space 3)} (hs : Standard ρ)
    (k : Fin 3) (hmax : ∀ j, Velocity.diagonal ρ j ≤ Velocity.diagonal ρ k)
    (hlarge : 2 < Velocity.diagonal ρ k) :
    MinDiffusion ρ (Velocity.diffusivity ρ k) := by
  have hdiag_nonneg (j : Fin 3) := hs.toSecondMoments.diag_nonneg j
  have htrace : ∑ j, Velocity.diagonal ρ j = 3 := hs.trace
  have hupper : Velocity.diagonal ρ k ≤ 3 := by
    have h := Finset.single_le_sum (f := Velocity.diagonal ρ)
      (fun j _ => hdiag_nonneg j) (Finset.mem_univ k)
    rw [htrace] at h
    exact h
  constructor
  · unfold Velocity.diffusivity order
    norm_num
    linarith
  constructor
  · unfold Velocity.diffusivity order
    norm_num
    linarith
  · intro j
    unfold Velocity.diffusivity order
    norm_num
    linarith [hmax j]

theorem axes {ξ : Curve 3} (hv : Weak ξ) (hn : Normalized (ξ 0))
    {w : Space 3} (hw : Aligned (ξ 0) w)
    (hl : Thin.transverse (ξ 0) w < 1) :
    ∃ (γ : Curve 3) (k : Fin 3), MomentFlow γ ∧
      MinDiffusion (γ 0) (Velocity.diffusivity (γ 0) k) ∧
      Thin.transverse (ξ 0) w = 2 * Velocity.diffusivity (γ 0) k ∧
      first (ξ 0) w = first (γ 0) (e k) ∧
      ∀ t, 0 < t → ScaledD γ t = ScaledD ξ t := by
  obtain ⟨P, hp, hf, hs⟩ := hn.axes
  obtain ⟨k, _, hmax⟩ := Finset.exists_max_image Finset.univ
    (Velocity.diagonal (P.image 1 (ξ 0))) Finset.univ_nonempty
  have hmax' (j : Fin 3) : Velocity.diagonal (P.image 1 (ξ 0)) j ≤
      Velocity.diagonal (P.image 1 (ξ 0)) k := hmax j (Finset.mem_univ _)
  have htop := aligned_on_top hn P hp hf hs hw hl k hmax'
  have hqw : (∫ v, (vdot w v)^2 ∂ξ 0) =
      Velocity.diagonal (P.image 1 (ξ 0)) k := by
    rw [quadratic_frame P hs hp hf w, htop.2]
    simp [e, htop.1]
  have hlarge : 2 < Velocity.diagonal (P.image 1 (ξ 0)) k := by
    have ht := Thin.transverse_eq hn w
    rw [ht, hqw] at hl
    norm_num at hl
    linarith
  let γ : Curve 3 := P.path 1 ξ
  have hm : MomentFlow γ := P.standard_path zero_lt_one hv hs
  have hzero : γ 0 = P.image 1 (ξ 0) := by
    dsimp [γ]
    exact P.path_zero 1 ξ
  have hmin : MinDiffusion (γ 0) (Velocity.diffusivity (γ 0) k) := by
    rw [hzero]
    exact top_min_diffusion hs k hmax' hlarge
  have htrans : Thin.transverse (ξ 0) w =
      2 * Velocity.diffusivity (γ 0) k := by
    rw [Thin.transverse_eq hn w, hqw, hzero, Velocity.diffusivity]
    norm_num [order]
    ring
  let axis : Space 3 := P.L.symm (e k)
  have hrep : w = (P.L w k) • axis := by
    apply P.L.injective
    calc
      P.L w = (P.L w k) • e k := htop.2
      _ = P.L ((P.L w k) • axis) := by simp [axis]
  have hfirst : first (ξ 0) w = first (γ 0) (e k) := by
    calc
      first (ξ 0) w = first (ξ 0) axis :=
        first_smul_sign (ρ := ξ 0) (P.L w k) htop.1 hrep
      _ = first (P.image 1 (ξ 0)) (e k) :=
        (first_image_axis (ξ 0) P hp hf k).symm
      _ = first (γ 0) (e k) := by rw [← hzero]
  refine ⟨γ, k, hm, hmin, htrans, hfirst, ?_⟩
  intro t ht
  rw [ScaledD, ScaledD, (hv.frame_at (static_estimate (by norm_num : 2 ≤ 3)) hn hf ht).2]

end Lift

end
end Landau.Sharp
