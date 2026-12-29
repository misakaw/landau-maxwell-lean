module
public import Sharp.Seed29Variation
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Stage
variable {d : ℕ}

variable {a b h τ c e x y z : ℝ}

/-- Each angle, time and signed displacement is at most τ.  Time
is also at most τ².  This keeps the constants independent of the mesh. -/
structure Range (a b h τ : ℝ) : Prop where
  time : 0 ≤ h
  cold : a ∈ Icc 0 τ
  hot : b ∈ Icc 0 τ
  short : h ≤ τ
  sq : h ≤ τ^2

theorem mul_abs {p q : ℝ} (he : 0 ≤ e) (he' : e ≤ p) (hx : |x| ≤ q) :
    |e*x| ≤ p*q := by
  rw [abs_mul,abs_of_nonneg he]
  exact mul_le_mul he' hx (abs_nonneg _) (he.trans he')

theorem cube_term (hc : 0 ≤ c) (ha : a ∈ Icc 0 τ)
    (hx : |x| ≤ c*a^3) : |x| ≤ c*τ^3 :=
  hx.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.1 ha.2 _) hc)

theorem sq_term (hc : 0 ≤ c) (ha : a ∈ Icc 0 τ)
    (hx : |x| ≤ c*a^2) : |x| ≤ c*τ^2 :=
  hx.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.1 ha.2 _) hc)

theorem time_term (hc : 0 ≤ c) (hp : Range a b h τ)
    (hx : |x| ≤ c*h^2) : |x| ≤ c*τ^3 := by
  rw [pow_succ τ 2]
  exact hx.trans (mul_le_mul_of_nonneg_left
    ((sq h).trans_le (mul_le_mul hp.sq hp.short hp.time (sq_nonneg _))) hc)

theorem mixed_term (hc : 0 ≤ c) (he : e ∈ Icc 0 (τ^2)) (ha : a ≤ τ)
    (hx : |x| ≤ c*a) : |e*x| ≤ c*τ^3 := by
  have hh := mul_abs he.1 he.2 (hx.trans (mul_le_mul_of_nonneg_left ha hc))
  rwa [show τ^2*(c*τ) = c*τ^3 by ring] at hh

theorem combo (hc : 0 ≤ c) (hp : Range a b h τ)
    {A B C D E F G J K L N P Q S : ℝ}
    (h₁ : |B-A-a*F-a^2/2*G| ≤ c*a^3)
    (h₂ : |C-B-b*J-b^2/2*K| ≤ c*b^3)
    (h₃ : |D-C-h*L| ≤ c*h^2) (h₄ : |E-D-h*N| ≤ c*h^2)
    (hk : |K-P| ≤ c*a)
    (hl : |L-Q| ≤ c*τ+c*τ)
    (hn : |N-S| ≤ c*τ+c*τ+c*τ+c*τ) :
    |E-(A+a*F+a^2/2*G+b*J+b^2/2*P+h*(Q+S))| ≤ 11*c*τ^3 := by
  have h₅ := mixed_term hc (e:=b^2/2) ⟨by positivity,
    (half_le_self (sq_nonneg b)).trans (pow_le_pow_left₀ hp.hot.1 hp.hot.2 2)⟩ hp.cold.2 hk
  have h₆ := mul_abs hp.time hp.sq hl
  have h₇ := mul_abs hp.time hp.sq hn
  replace h₁ := cube_term hc hp.cold h₁
  replace h₂ := cube_term hc hp.hot h₂
  replace h₃ := time_term hc hp h₃
  replace h₄ := time_term hc hp h₄
  rw [abs_le] at h₁ h₂ h₃ h₄ h₅ h₆ h₇ ⊢
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2,h₄.1,h₄.2,
    h₅.1,h₅.2,h₆.1,h₆.2,h₇.1,h₇.2]

theorem combo_signed (hc : 0 ≤ c) (hp : Range a b h τ) (he : |e| ≤ τ)
    {B C D E J P : ℝ}
    (h₂ : |C-B-b*J| ≤ c*b^2)
    (h₃ : |D-C| ≤ c*h) (h₄ : |E-D| ≤ c*h)
    (hj : |J-P| ≤ c*a) :
    |e*E-(e*B+e*b*P)| ≤ 4*c*τ^3 := by
  have h₅ := mul_abs hp.hot.1 hp.hot.2
    (hj.trans (mul_le_mul_of_nonneg_left hp.cold.2 hc))
  replace h₂ := sq_term hc hp.hot h₂
  replace h₃ := h₃.trans (mul_le_mul_of_nonneg_left hp.sq hc)
  replace h₄ := h₄.trans (mul_le_mul_of_nonneg_left hp.sq hc)
  have ht : |E-B-b*P| ≤ 4*c*τ^2 := by
    rw [abs_le] at h₂ h₃ h₄ h₅ ⊢
    constructor <;> linarith only [h₂.1,h₂.2,h₃.1,h₃.2,h₄.1,h₄.2,h₅.1,h₅.2]
  rw [show e*E-(e*B+e*b*P)=e*(E-B-b*P) by ring,abs_mul]
  exact (mul_le_mul he ht (abs_nonneg _) ((abs_nonneg _).trans he)).trans_eq (by ring)

#print axioms combo
#print axioms combo_signed

end Stage
end
end Landau.Sharp
