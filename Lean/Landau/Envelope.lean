module

public import Landau.ConditionalMoments

@[expose] public section

/-!
# Gaussian upper bounds for time-dependent fields

An envelope may depend polynomially on the Gaussian increment. Dependence
on the velocity itself is limited by a separate weight. We only use the
weights 1 and 1 + |x|².
-/

namespace Landau.Velocity
open MeasureTheory Set Angular
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

variable {d : ℕ} {ν : Curve d} {r s : ℝ} {w : Space d → ℝ} {F G : Path d}

def momentWeight (x : Space d) := 1 + r2 x

def Envelope (ν : Curve d) (r s : ℝ) (w : Space d → ℝ) (F : Path d) : Prop :=
  ∃ p : Space d → ℝ, GaussTerm p ∧ ∀ t, 0 ≤ t → Standard (ν t) → ∀ x,
    ‖mix (ν t) r s x * F t x‖ ≤ w x * average (ν t) r p x

abbrev Squared (ν : Curve d) (r s : ℝ) (w : Space d → ℝ) (F : Path d) :=
  Envelope ν r s w (fun t x => F t x ^ 2)

namespace Envelope

theorem zero : Envelope ν r s w (fun _ _ => 0) := by
  have h := (GaussTerm.normal (d := d) (show 0 < (1:ℝ) by norm_num)).scale 0
  refine ⟨_,h,fun t _ _ x => ?_⟩
  simp [average]

theorem congr (h : Envelope ν r s w F) (he : ∀ t, 0 ≤ t → Standard (ν t) →
    ∀ x, F t x = G t x) : Envelope ν r s w G := by
  obtain ⟨p,hp,hb⟩ := h
  refine ⟨p,hp,fun t ht hn x => ?_⟩
  rw [← he t ht hn x]
  exact hb t ht hn x

theorem mono (h : Envelope ν r s w F)
    (he : ∀ t, 0 ≤ t → Standard (ν t) → ∀ x, ‖G t x‖ ≤ ‖F t x‖) :
    Envelope ν r s w G := by
  obtain ⟨p,hp,hb⟩ := h
  refine ⟨p,hp,fun t ht hn x => ?_⟩
  apply le_trans _ (hb t ht hn x)
  rw [norm_mul,norm_mul]
  exact mul_le_mul_of_nonneg_left (he t ht hn x) (norm_nonneg _)

theorem add (h : Envelope ν r s w F) (k : Envelope ν r s w G) :
    Envelope ν r s w (fun t x => F t x+G t x) := by
  obtain ⟨p,hp,h₁⟩ := h
  obtain ⟨q,hq,h₂⟩ := k
  refine ⟨_,hp.plus hq,fun t ht hn x => ?_⟩
  let _ := hn.prob
  rw [mul_add,average_plus x _ hp hq,mul_add]
  exact (norm_add_le _ _).trans (add_le_add (h₁ t ht hn x) (h₂ t ht hn x))

theorem times {A : ℝ → ℝ} {C : ℝ} (h : Envelope ν r s w F)
    (hC : ∀ t, 0 ≤ t → Standard (ν t) → ‖A t‖ ≤ C) :
    Envelope ν r s w (fun t x => A t * F t x) := by
  obtain ⟨p,hp,h₁⟩ := h
  refine ⟨_,hp.scale C,fun t ht hn x => ?_⟩
  rw [mul_left_comm,average_scale,norm_mul,mul_left_comm (w x)]
  exact mul_le_mul (hC t ht hn) (h₁ t ht hn x) (norm_nonneg _)
    ((norm_nonneg _).trans (hC t ht hn))

theorem scale (c : ℝ) (h : Envelope ν r s w F) :
    Envelope ν r s w (fun t x => c * F t x) :=
  h.times (C := ‖c‖) (fun _ _ _ => le_rfl)

theorem sub (h : Envelope ν r s w F) (k : Envelope ν r s w G) :
    Envelope ν r s w (fun t x => F t x-G t x) :=
  (h.add (k.scale (-1))).congr fun _ _ _ _ => by ring

theorem product (h : Squared ν r s w F) (k : Squared ν r s w G) :
    Envelope ν r s w (fun t x => F t x * G t x) := by
  refine (h.add k).mono ?_
  intro t _ _ x
  rw [Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (add_nonneg (sq_nonneg (F t x)) (sq_nonneg (G t x)))]
  exact abs_le.mpr ⟨by nlinarith [sq_nonneg (F t x + G t x)],
    by nlinarith [sq_nonneg (F t x - G t x)]⟩

theorem sub_square (h : Squared ν r s w F) (k : Squared ν r s w G) :
    Squared ν r s w (fun t x => F t x - G t x) := by
  refine ((h.add k).scale 2).mono ?_
  intro t _ _ x
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),Real.norm_eq_abs]
  exact le_trans (by nlinarith [sq_nonneg (F t x + G t x)]) (le_abs_self _)

theorem sum {ι : Type*} (S : Finset ι) {V : ι → Path d}
    (h : ∀ i ∈ S, Envelope ν r s w (V i)) :
    Envelope ν r s w (fun t x => ∑ i ∈ S, V i t x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem sum_all {ι : Type*} [Fintype ι] {V : ι → Path d}
    (h : ∀ i, Envelope ν r s w (V i)) :
    Envelope ν r s w (fun t x => ∑ i, V i t x) := sum _ fun i _ => h i

theorem half_sum {V : Fin d → Fin d → Path d}
    (h : ∀ i j, Envelope ν r s w (V i j)) :
    Envelope ν r s w (fun t x => half (fun i j => V i j t x)) :=
  ((sum_all fun i => sum_all (h i)).scale (1/2)).congr fun _ _ _ _ => by unfold half; ring

theorem enlarge (h : Envelope ν r s (fun _ => 1) F) :
    Envelope ν r s momentWeight F := by
  obtain ⟨p,hp,hb⟩ := h
  refine ⟨p,hp,fun t ht hn x => ?_⟩
  have hx := hb t ht hn x
  rw [one_mul] at hx
  exact hx.trans (le_mul_of_one_le_left ((norm_nonneg _).trans hx) (le_add_of_nonneg_right
    (r2_nonneg x)))

theorem coord_square (h : Squared ν r s (fun _ => 1) F) (i : Fin d) :
    Squared ν r s momentWeight (fun t x => x i * F t x) := by
  obtain ⟨p,hp,hb⟩ := h
  refine ⟨p,hp,fun t ht hn x => ?_⟩
  have hx := hb t ht hn x
  rw [one_mul] at hx
  have hi : (x i)^2 ≤ momentWeight x :=
    (Finset.single_le_sum (f := fun j => (x j)^2) (fun j _ => sq_nonneg _)
      (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)
  dsimp only
  rw [mul_pow,mul_left_comm,norm_mul,Real.norm_eq_abs ((x i)^2),abs_of_nonneg (sq_nonneg _)]
  exact mul_le_mul hi hx (norm_nonneg _) ((sq_nonneg _).trans hi)

end Envelope
end
end Landau.Velocity
