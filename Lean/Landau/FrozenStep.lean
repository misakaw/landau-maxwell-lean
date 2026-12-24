module

public import Landau.SampleVariation
public import Landau.SampleClock

@[expose] public section

/-! A frozen-coefficient increment based at a genuine sample position.
Only the random starting value of the running sum is carried from the
previous coarse interval. -/

namespace Landau.Velocity.Walk
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000

variable {d : ℕ} {k l n : ℕ} {t s δ : ℝ}

variable {S : System d} {x : Space d} {Y : Seed d → Space d} {r T ε : ℝ}

def frozen (S : System d) (δ : ℝ) (x : Space d) (s : ℝ) (k l : ℕ) (w : Seed d) :=
  (l*δ-k*δ) • S.drift (S.sample δ x k w) +
    ∑ a, (signal δ a l w - signal δ a k w) • S.noise a s (S.sample δ x k w)

theorem frozen_past (S : System d) (δ : ℝ) (x : Space d) (s : ℝ) (hkl : k ≤ l) :
    Past l (frozen S δ x s k l) := by
  intro w v he
  unfold frozen System.sample
  rw [((iterate_past (S.step δ) x k).mono hkl) w v he]
  congr 1
  exact Finset.sum_congr rfl fun a _ => by
    rw [signal_past _ a l w v he,((signal_past _ a k).mono hkl) w v he]

theorem frozen_begin (S : System d) (δ : ℝ) (x : Space d) (s : ℝ) (k : ℕ) :
    frozen S δ x s k k = 0 := by
  funext w
  simp [frozen]

theorem frozen_next (S : System d) (δ : ℝ) (x : Space d) (s : ℝ) (k l : ℕ)
    (y : Space d) (w : Seed d) :
    y + frozen S δ x s k (l+1) w =
      move δ (y + frozen S δ x s k l w) (S.drift (S.sample δ x k w))
        (S.noise (w l).1 s (S.sample δ x k w)) (w l).2 := by
  have he (a : Channel d) : signal δ a (l+1) w - signal δ a k w =
      (signal δ a l w - signal δ a k w) + kick δ a (w l) := by
    rw [signal_succ]; ring
  have ht : (↑(l+1) : ℝ)*δ-k*δ = (l*δ-k*δ)+δ := by push_cast; ring
  unfold frozen
  simp only [he,ht,add_smul,Finset.sum_add_distrib,kick_sum]
  cases (w l).2 <;> simp only [move,ite_true,Bool.false_eq_true,ite_false,neg_smul] <;> abel

variable [NeZero d]

def sampleError (S : System d) (δ : ℝ) (x : Space d) (k : ℕ) (Y : Seed d → Space d) :=
  ∫ w, r2 (S.sample δ x k w - Y w) ∂toss d

theorem sampleError_nonneg (S : System d) (δ : ℝ) (x : Space d) (k : ℕ) (Y : Seed d → Space d) :
    0 ≤ sampleError S δ x k Y := integral_nonneg fun _ => r2_nonneg _

theorem System.Variation.one_step (h : S.Variation x T r ε) (hδ : 0 < δ) (hd : δ ≤ 1)
    (hs : s ∈ Icc 0 T) (hkl : k ≤ l) (hl : l*δ ≤ T)
    (hs' : |l*δ-s| ≤ r) (hlen : l*δ-k*δ ≤ 2*r) (hy : Past k Y) :
    sampleError S δ x (l+1) (Y + frozen S δ x s k (l+1)) + 3*ε ≤
      (1+δ)*(sampleError S δ x l (Y + frozen S δ x s k l) + 3*ε) := by
  obtain ⟨H,hp,hi,hH⟩ := h δ hδ hd s hs k l hkl hl hs' hlen
  let X := S.sample δ x
  let Z := Y + frozen S δ x s k l
  let D := fun w => X l w - Z w
  let b := fun w => S.drift (X l w) - S.drift (X k w)
  let σ := fun w a => S.noise a (l*δ) (X l w) - S.noise a s (X k w)
  let F := fun w (u : Event d) => r2 (move δ (D w) (b w) (σ w u.1) u.2)
  have hX : Past l (X l) := iterate_past _ _ _
  have hZ : Past l Z := ((hy.mono hkl).pair (frozen_past S δ x s hkl)).comp fun p => p.1+p.2
  have hD : Past l D := (hX.pair hZ).comp fun p => p.1-p.2
  have hU : Past l (X k) := (iterate_past _ _ _).mono hkl
  have hF : Past l F := by
    intro w v hw
    unfold F b σ
    rw [hD w v hw,hX w v hw,hU w v hw]
  have he (w : Seed d) : X (l+1) w - (Y + frozen S δ x s k (l+1)) w =
      move δ (D w) (b w) (σ w (w l).1) (w l).2 := by
    rw [Pi.add_apply,frozen_next]
    exact move_diff _ _ _ _ _ _ _
  have hb : (∫ w, F w (w l) ∂toss d) ≤ ∫ w, (1+δ)*r2 (D w)+ 3*δ*H w ∂toss d := by
    rw [hF.average]
    refine integral_mono (hF.comp uniform).int
      (((hD.comp r2).int.const_mul _).add (hp.int.const_mul _)) ?_
    intro w
    change uniform (F w) ≤ (1+δ)*r2 (D w)+ 3*δ*H w
    rw [uniform_pair]
    apply uniform_le
    intro a
    have h₁ : r2 (b w) ≤ H w := hH w none
    have h₂ : r2 (σ w a) ≤ H w := hH w (some a)
    apply (move_growth (D w) (b w) (σ w a) hδ.le hd).trans
    linarith only [mul_le_mul_of_nonneg_left h₁ hδ.le,mul_le_mul_of_nonneg_left h₂ hδ.le]
  rw [integral_add ((hD.comp r2).int.const_mul _) (hp.int.const_mul _),
    integral_const_mul,integral_const_mul] at hb
  change (∫ w, r2 (X (l+1) w - (Y + frozen S δ x s k (l+1)) w) ∂toss d) + 3*ε ≤
    (1+δ)*((∫ w, r2 (D w) ∂toss d)+3*ε)
  simp_rw [he]
  change (∫ w, F w (w l) ∂toss d) + 3*ε ≤ _
  linarith only [hb,mul_le_mul_of_nonneg_left hi hδ.le]

end
end Landau.Velocity.Walk
