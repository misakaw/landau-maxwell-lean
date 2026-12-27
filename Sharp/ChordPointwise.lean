module
public import Sharp.ChordForm
public import Sharp.ChordAverages
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}


namespace Chord

theorem axis_square (i : Fin d) (p : Space d) (A : ℝ) :
    r2 (e i-A • p) = 1-2*A*p i + A^2*r2 p := by
  rw [sub_eq_add_neg,← neg_smul,square_add,pair_smul,pair_comm (e i),pair_basis,
    r2_smul,basis_r2]
  ring

theorem chord_arithmetic {A L R U V W S r y : ℝ} (ha : 0 < A) (hl : 0 < L)
    (h : R ≤ A*(A+L)*U + (A+L)/L*V) (hs : S = W+U) :
    2*y-S ≤ 1/A-R/(A*(A+L)) - (W-A*r) + (V-L*(1-2*A*y+A^2*r))/(A*L) := by
  have he : R/(A*(A+L)) ≤ U+V/(A*L) := by
    rw [div_le_iff₀ (by positivity : 0 < A*(A+L))]
    exact h.trans_eq (by field_simp)
  rw [hs]
  apply le_trans _ (add_le_add (sub_le_sub (sub_le_sub le_rfl he) le_rfl) le_rfl)
  exact le_of_eq (by field_simp; ring)

def cap (A L R : ℝ) := 1/A-R/(A*(A+L))

def excess (c : ℝ → ℝ) (b h : ℝ) (w : History d) (p : Space d) :=
  energyOf (scalar c) h w p-b*r2 p

theorem chord_path {c l : ℝ → ℝ} {M : ℝ → Space d}
    (hm : ∀ s, 0 ≤ s → ∀ i, c s ≤ M s i)
    (hu : ∀ s, 0 ≤ s → ∀ i, M s i ≤ c s + l s) (hh : 0 ≤ h)
    {A L : ℝ} (ha : 0 < A) (hl : 0 < L) (w : History d) (p : Space d) (i : Fin d) :
    2*p i - energyOf M h w p ≤
    cap A L (energyOf (M - scalar c) h w (e i)) - excess c A h w p +
      excess l L h w (e i-A • p)/(A*L) := by
  let N := M - scalar c
  have hn : ∀ s, 0 ≤ s → ∀ i, 0 ≤ N s i :=
    fun s hs i => sub_nonneg.mpr (hm s hs i)
  have hb : ∀ s, 0 ≤ s → ∀ i, N s i ≤ scalar l s i := by
    intro s hs i
    change M s i-c s ≤ l s
    linarith only [hu s hs i]
  have he := energy_split hh hn ha hl w (e i) p
  have hh' := he.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (energy_mono hh hb w (e i - A • p)) (by positivity)))
  have hs : energyOf M h w p = energyOf (scalar c) h w p + energyOf N h w p := by
    rw [← energy_add,show scalar c + N = M by unfold N; abel]
  unfold cap excess
  rw [axis_square]
  exact chord_arithmetic ha hl hh' hs

#print axioms chord_path

end Chord

end
end Landau.Sharp
