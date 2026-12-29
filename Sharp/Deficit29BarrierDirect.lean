module
public import Sharp.Deficit29BarrierCore
public import Sharp.Splice29Edge
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
@[expose] public section
namespace Landau.Sharp
open Set Filter Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

private theorem deficit29_list_abs_sum_bound (l : List ℝ) :
    |l.sum| ≤ (l.map abs).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
      simp only [List.sum_cons, List.map_cons]
      calc
        |a + l.sum| ≤ |a| + |l.sum| := abs_add_le _ _
        _ ≤ |a| + (l.map abs).sum := by linarith [ih]

private def deficit29EdgeBarrier {ι : Type} (K : ℕ) (S eps M : ℝ)
    (p : ι → ℕ) (w : ι → ℝ) (i : ι) (r : ℝ) : ℝ :=
  w i * S ^ (K + 1) * r ^ (p i + K + 1) + eps * Real.exp (M * r)

def deficit29EdgeRowAbs {ι : Type} (q : ℕ) (c : ℝ → Sill.Data)
    (edges : ι → List (Splice.Edge ι)) (r : ℝ) (i : ι) : ℝ :=
  ((edges i).map fun e => |e.val q (c r)|).sum

def deficit29EdgeRowPoly {ι : Type} (K : ℕ) (S : ℝ) (q : ℕ)
    (c : ℝ → Sill.Data) (p : ι → ℕ) (w : ι → ℝ)
    (edges : ι → List (Splice.Edge ι)) (r : ℝ) (i : ι) : ℝ :=
  ((edges i).map fun e =>
    |e.val q (c r)| * (w e.dst * S ^ (K + 1) * r ^ (p e.dst + K + 1))).sum

/-- Direct raw-error barrier for finite `Splice.Edge` rows. Its only path
regularity requirement is continuity of the raw error itself. -/
theorem deficit29_splice_raw_epsilon_barrier
    {ι : Type} [Fintype ι] [Nonempty ι]
    {T : ℝ} (_hT : 0 < T) (K : ℕ) (S eps M : ℝ)
    (hS : 0 < S) (heps : 0 < eps)
    (q : ℕ) (c : ℝ → Sill.Data) (edges : ι → List (Splice.Edge ι))
    (p : ι → ℕ) (x : ι → ℝ → ℝ) (residual : ℝ → ι → ℝ)
    (w : ι → ℝ)
    (hxcont : ∀ i, ContinuousOn (x i) (Icc 0 T))
    (hxzero : ∀ i, x i 0 = 0)
    (hw : ∀ i, 0 < w i)
    (hrow : ∀ i r, r ∈ Icc 0 T → deficit29EdgeRowAbs q c edges r i ≤ M)
    (hbudget : ∀ r, r ∈ Ioc 0 T → ∀ i,
      |residual r i| + deficit29EdgeRowPoly K S q c p w edges r i <
        w i * S ^ (K + 1) * (((p i + K + 1 : ℕ) : ℝ)) * r ^ (p i + K))
    (hode : ∀ i r, r ∈ Ioc 0 T →
      HasDerivAt (x i)
        (Splice.applyRow q (c r) (fun j => x j r) (edges i) + residual r i) r) :
    ∀ i r, r ∈ Icc 0 T →
      |x i r| ≤ w i * S ^ (K + 1) * r ^ (p i + K + 1) + eps * Real.exp (M * r) := by
  classical
  intro i₀ t ht
  let b : ι → ℝ → ℝ := deficit29EdgeBarrier K S eps M p w
  let m : ℝ → ℝ := fun r => Finset.univ.sup' Finset.univ_nonempty
    (fun i => |x i r| / b i r)
  have hbpos : ∀ i r, 0 ≤ r → 0 < b i r := by
    intro i r hr
    have hp : 0 ≤ w i * S ^ (K + 1) * r ^ (p i + K + 1) :=
      mul_nonneg (mul_nonneg (hw i).le (pow_nonneg hS.le _)) (pow_nonneg hr _)
    have he : 0 < eps * Real.exp (M * r) := mul_pos heps (Real.exp_pos _)
    dsimp [b, deficit29EdgeBarrier]
    linarith
  have hbcont : ∀ i, ContinuousOn (b i) (Icc 0 T) := by
    intro i
    unfold b deficit29EdgeBarrier
    fun_prop
  have hmcont : ContinuousOn m (Icc 0 t) := by
    unfold m
    apply ContinuousOn.finset_sup'_apply Finset.univ_nonempty
    intro i hi
    have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht.2
    have hbi := (hbcont i).mono hsub
    have hbi0 : ∀ r ∈ Icc 0 t, b i r ≠ 0 := fun r hr => ne_of_gt (hbpos i r hr.1)
    exact ((hxcont i).mono hsub).abs.div hbi hbi0
  have hm0 : m 0 = 0 := by
    apply le_antisymm
    · unfold m
      apply Finset.sup'_le
      intro i hi
      simp [hxzero i]
    · obtain ⟨i⟩ := ‹Nonempty ι›
      have hle := Finset.le_sup' (f := fun j => |x j 0| / b j 0) (by simp : i ∈ Finset.univ)
      simpa [hxzero i] using hle
  by_contra hnot
  have hbad : m t > 1 := by
    have hb : 0 < b i₀ t := hbpos i₀ t ht.1
    have hnot' : ¬ |x i₀ t| ≤ b i₀ t := by simpa [b, deficit29EdgeBarrier] using hnot
    have hr : 1 < |x i₀ t| / b i₀ t := (one_lt_div hb).2 (lt_of_not_ge hnot')
    have hs := Finset.le_sup' (f := fun i => |x i t| / b i t) (by simp : i₀ ∈ Finset.univ)
    exact lt_of_lt_of_le hr hs
  obtain ⟨s, hs, hsmax⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc 0 t).Nonempty from ⟨0, by simp [ht.1]⟩) hmcont
  have hspos : 0 < s := by
    by_contra hn
    have hs0 : s = 0 := le_antisymm (le_of_not_gt hn) hs.1
    have hle := hsmax ⟨ht.1, le_rfl⟩
    have hle0 : m t ≤ 0 := by simpa [hs0, hm0] using hle
    linarith [hbad]
  have hms : 1 < m s := lt_of_lt_of_le hbad (hsmax ⟨ht.1, le_rfl⟩)
  obtain ⟨k, hk, hcontact⟩ :=
    Finset.exists_mem_eq_sup' (s := Finset.univ) (H := Finset.univ_nonempty)
      (f := fun i => |x i s| / b i s)
  have hmaxk : IsMaxOn (fun r => |x k r| / b k r) (Icc 0 t) s := by
    intro r hr
    have hl := Finset.le_sup' (f := fun i => |x i r| / b i r) (by simp : k ∈ Finset.univ)
    calc
      |x k r| / b k r ≤ m r := hl
      _ ≤ m s := hsmax hr
      _ = |x k s| / b k s := by simpa [m] using hcontact
  have hks : |x k s| / b k s = m s := by simpa [m] using hcontact.symm
  have hxk : x k s ≠ 0 := by
    intro hz
    rw [hz, abs_zero, zero_div] at hks
    linarith [hms]
  have hodek := hode k s ⟨hspos, le_trans hs.2 ht.2⟩
  let dx : ℝ := Splice.applyRow q (c s) (fun j => x j s) (edges k) + residual s k
  let dabs : ℝ := if 0 < x k s then dx else -dx
  have hxa : HasDerivAt (fun r => |x k r|) dabs s := by
    by_cases hxpos : 0 < x k s
    · have hh := (hasDerivAt_abs_pos hxpos).comp s hodek
      change HasDerivAt (fun r => |x k r|) (1 * dx) s at hh
      simpa [dabs, dx, hxpos] using hh
    · have hxneg : x k s < 0 := lt_of_le_of_ne (le_of_not_gt hxpos) hxk
      have hh := (hasDerivAt_abs_neg hxneg).comp s hodek
      change HasDerivAt (fun r => |x k r|) (-1 * dx) s at hh
      simpa [dabs, dx, hxpos] using hh
  let bd : ℝ := ((p k + K + 1 : ℕ) : ℝ) * w k * S ^ (K + 1) * s ^ (p k + K) +
    eps * M * Real.exp (M * s)
  have hbderiv : HasDerivAt (b k) bd s := by
    unfold b deficit29EdgeBarrier
    have hpoly := (hasDerivAt_pow (p k + K + 1) s).const_mul (w k * S ^ (K + 1))
    have hexp := (((hasDerivAt_id' s).const_mul M).exp).const_mul eps
    have hn : p k + K + 1 - 1 = p k + K := by omega
    dsimp [bd]
    convert hpoly.add hexp using 1
    rw [hn]
    ring
  have hphiD : DifferentiableAt ℝ (fun r => |x k r| / b k r) s := by
    have hb0 : b k s ≠ 0 := ne_of_gt (hbpos k s hspos.le)
    exact (hxa.div hbderiv hb0).differentiableAt
  have hmaxder := deficit29_max_deriv_nonneg hspos hs.2 hmaxk hphiD
  have hcontactval : |x k s| = m s * b k s := by
    calc
      |x k s| = (|x k s| / b k s) * b k s := by field_simp [ne_of_gt (hbpos k s hspos.le)]
      _ = m s * b k s := by rw [hks]
  have hu : ∀ j, |x j s| ≤ m s * b j s := by
    intro j
    have hj : |x j s| / b j s ≤ m s :=
      Finset.le_sup' (f := fun l => |x l s| / b l s) (by simp : j ∈ Finset.univ)
    exact (div_le_iff₀ (hbpos j s hspos.le)).mp hj
  have hrowk := hrow k s ⟨hs.1, le_trans hs.2 ht.2⟩
  have hbudgetk := hbudget s ⟨hspos, le_trans hs.2 ht.2⟩ k
  have hex : 0 < eps * Real.exp (M * s) := mul_pos heps (Real.exp_pos _)
  have hsumx : ((edges k).map fun e => |e.val q (c s)| * |x e.dst s|).sum ≤
      m s * (deficit29EdgeRowPoly K S q c p w edges s k +
        eps * Real.exp (M * s) * deficit29EdgeRowAbs q c edges s k) := by
    have hp : ∀ e ∈ edges k,
        |e.val q (c s)| * |x e.dst s| ≤
          m s * (|e.val q (c s)| * (w e.dst * S ^ (K + 1) * s ^ (p e.dst + K + 1)) +
            eps * Real.exp (M * s) * |e.val q (c s)|) := by
      intro e he
      have hxe := hu e.dst
      have hbe : b e.dst s = w e.dst * S ^ (K + 1) * s ^ (p e.dst + K + 1) +
          eps * Real.exp (M * s) := by simp [b, deficit29EdgeBarrier]
      rw [hbe] at hxe
      have hn : 0 ≤ m s := le_trans (by norm_num) hms.le
      have hA : 0 ≤ |e.val q (c s)| := abs_nonneg _
      have hm := mul_le_mul_of_nonneg_left hxe hA
      nlinarith [hm]
    calc
      ((edges k).map fun e => |e.val q (c s)| * |x e.dst s|).sum ≤
          ((edges k).map fun e =>
            m s * (|e.val q (c s)| * (w e.dst * S ^ (K + 1) * s ^ (p e.dst + K + 1)) +
              eps * Real.exp (M * s) * |e.val q (c s)|)).sum := by
                apply List.sum_le_sum
                intro e he
                exact hp e he
      _ = m s * (deficit29EdgeRowPoly K S q c p w edges s k +
          eps * Real.exp (M * s) * deficit29EdgeRowAbs q c edges s k) := by
            simp [deficit29EdgeRowPoly, deficit29EdgeRowAbs, List.sum_map_mul_left]
  have hterm : ((edges k).map fun e => |e.val q (c s)| * |x e.dst s|).sum +
      |residual s k| < m s * bd := by
    have hmain : deficit29EdgeRowPoly K S q c p w edges s k + |residual s k| <
        w k * S ^ (K + 1) * (((p k + K + 1 : ℕ) : ℝ)) * s ^ (p k + K) := by
      simpa [add_comm] using hbudgetk
    have hmpos : 0 < m s := lt_trans (by norm_num) hms
    have hscaled := mul_lt_mul_of_pos_left hmain hmpos
    have hrowM := mul_le_mul_of_nonneg_left hrowk
      (mul_nonneg hmpos.le hex.le)
    have hrowterm : eps * Real.exp (M * s) * deficit29EdgeRowAbs q c edges s k ≤
        eps * Real.exp (M * s) * M := by
      exact mul_le_mul_of_nonneg_left hrowk hex.le
    have hforceScale : |residual s k| ≤ m s * |residual s k| := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hms.le) (abs_nonneg (residual s k))]
    calc
      ((edges k).map fun e => |e.val q (c s)| * |x e.dst s|).sum + |residual s k| ≤
          m s * (deficit29EdgeRowPoly K S q c p w edges s k +
            eps * Real.exp (M * s) * deficit29EdgeRowAbs q c edges s k) +
            m s * |residual s k| := by
              linarith [hsumx, hforceScale]
      _ ≤ m s * (deficit29EdgeRowPoly K S q c p w edges s k + |residual s k|) +
          m s * (eps * Real.exp (M * s) * M) := by
            nlinarith [hrowterm, hms]
      _ < m s * (w k * S ^ (K + 1) * (((p k + K + 1 : ℕ) : ℝ)) *
            s ^ (p k + K)) + m s * (eps * Real.exp (M * s) * M) :=
              by nlinarith [hscaled]
      _ = m s * bd := by dsimp [bd]; ring
  have hxaBound : dabs ≤ ((edges k).map fun e => |e.val q (c s)| * |x e.dst s|).sum +
      |residual s k| := by
    have hdxabs : |dx| ≤ ((edges k).map fun e => |e.val q (c s)| * |x e.dst s|).sum +
        |residual s k| := by
      dsimp [dx, Splice.applyRow]
      calc
        |((edges k).map (fun e => e.val q (c s) * x e.dst s)).sum + residual s k| ≤
            |((edges k).map (fun e => e.val q (c s) * x e.dst s)).sum| + |residual s k| :=
              abs_add_le _ _
        _ ≤ (((edges k).map (fun e => |e.val q (c s) * x e.dst s|)).sum) + |residual s k| := by
              have habs := deficit29_list_abs_sum_bound
                ((edges k).map fun e => e.val q (c s) * x e.dst s)
              have habs' : |((edges k).map (fun e => e.val q (c s) * x e.dst s)).sum| ≤
                  ((edges k).map (fun e => |e.val q (c s) * x e.dst s|)).sum := by
                simpa only [List.map_map, Function.comp_def] using habs
              nlinarith [habs']
        _ = ((edges k).map (fun e => |e.val q (c s)| * |x e.dst s|)).sum +
            |residual s k| := by simp_rw [abs_mul]
    by_cases hxpos : 0 < x k s
    · have hd : dabs = dx := by simp [dabs, hxpos]
      rw [hd]
      exact le_trans (le_abs_self dx) hdxabs
    · have hxneg : x k s < 0 := lt_of_le_of_ne (le_of_not_gt hxpos) hxk
      have hd : dabs = -dx := by simp [dabs, hxpos]
      rw [hd]
      exact le_trans (neg_le_abs dx) hdxabs
  have hderivneg : deriv (fun r => |x k r| / b k r) s < 0 := by
    have hxaLt : dabs < m s * bd := lt_of_le_of_lt hxaBound hterm
    have hb0 : b k s ≠ 0 := ne_of_gt (hbpos k s hspos.le)
    have hderivEq : deriv (fun r => |x k r| / b k r) s =
        (dabs - m s * bd) / b k s := by
      change deriv ((fun r => |x k r|) / b k) s = _
      rw [(hxa.div hbderiv hb0).deriv]
      rw [hcontactval]
      field_simp [hb0]
    rw [hderivEq]
    exact div_neg_of_neg_of_pos (by linarith [hxaLt]) (hbpos k s hspos.le)
  exact (not_lt_of_ge hmaxder hderivneg)

end
end Landau.Sharp
