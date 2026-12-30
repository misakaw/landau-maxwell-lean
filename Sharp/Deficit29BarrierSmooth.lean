module
public import Sharp.Deficit29BarrierDirect
public import Sharp.Sill29Fields
@[expose] public section
namespace Landau.Sharp
open Set Filter Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

/-- Smooth Sill data make every finite edge row uniformly bounded on the
compact clock interval. -/
theorem deficit29_splice_row_abs_bound_exists
    {ι : Type} [Fintype ι] [Nonempty ι] (q : ℕ) (c : ℝ → Sill.Data)
    (edges : ι → List (Splice.Edge ι)) (hsmooth : Sill.Smooth c) :
    ∃ M : ℝ, ∀ i r, r ∈ Icc (0:ℝ) 1 → deficit29EdgeRowAbs q c edges r i ≤ M := by
  rcases hsmooth with ⟨hS,hB,hB₁,hL,hL₁,hH,hH₁⟩
  have hletter : ∀ l : Splice.Letter,
      ContinuousOn (fun r => Splice.letter (c r) l) (Icc (0:ℝ) 1) := by
    intro l
    cases l with
    | S => simpa [Splice.letter] using hS
    | B => simpa [Splice.letter] using hB
    | B₁ => simpa [Splice.letter] using hB₁
    | L => simpa [Splice.letter] using hL
    | L₁ => simpa [Splice.letter] using hL₁
    | H => simpa [Splice.letter] using hH
    | H₁ => simpa [Splice.letter] using hH₁
  have hprod : ∀ ls : List Splice.Letter,
      ContinuousOn (fun r => (ls.map fun l => Splice.letter (c r) l).prod)
        (Icc (0:ℝ) 1) := by
    intro ls
    induction ls with
    | nil => simp only [List.map_nil, List.prod_nil]; fun_prop
    | cons l ls ih =>
      simp only [List.map_cons, List.prod_cons]
      exact (hletter l).mul ih
  have hedge : ∀ e : Splice.Edge ι,
      ContinuousOn (fun r => e.val q (c r)) (Icc (0:ℝ) 1) := by
    intro e
    unfold Splice.Edge.val
    exact (continuousOn_const.mul continuousOn_const).mul (hprod e.symbols)
  have hlistcont : ∀ ls : List (Splice.Edge ι),
      ContinuousOn (fun r => (ls.map fun e => |e.val q (c r)|).sum)
        (Icc (0:ℝ) 1) := by
    intro ls
    induction ls with
    | nil => simp only [List.map_nil, List.sum_nil]; fun_prop
    | cons e rest ih =>
      simp only [List.map_cons, List.sum_cons]
      exact (hedge e).abs.add ih
  have hrowcont : ∀ i, ContinuousOn (fun r => deficit29EdgeRowAbs q c edges r i)
      (Icc (0:ℝ) 1) := by
    intro i
    exact hlistcont (edges i)
  have hbound : ∀ i, ∃ B : ℝ, ∀ r, r ∈ Icc (0:ℝ) 1 →
      deficit29EdgeRowAbs q c edges r i ≤ B := by
    intro i
    obtain ⟨B,hB⟩ := isCompact_Icc.bddAbove_image (hrowcont i)
    refine ⟨B,?_⟩
    intro r hr
    exact hB ⟨r,hr,rfl⟩
  choose B hB using hbound
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty B
  refine ⟨M,?_⟩
  intro i r hr
  exact (hB i r hr).trans (Finset.le_sup' (f := B) (by simp : i ∈ Finset.univ))

/-- Smooth-path wrapper for the raw epsilon barrier; callers need only give
the row residual budget and the componentwise `HasDerivAt` equation. -/
theorem deficit29_splice_raw_epsilon_barrier_of_smooth
    {ι : Type} [Fintype ι] [Nonempty ι]
    (K : ℕ) (S eps : ℝ) (hS : 0 < S) (heps : 0 < eps)
    (q : ℕ) (c : ℝ → Sill.Data) (hsmooth : Sill.Smooth c)
    (edges : ι → List (Splice.Edge ι)) (p : ι → ℕ)
    (x : ι → ℝ → ℝ) (residual : ℝ → ι → ℝ) (w : ι → ℝ)
    (hxcont : ∀ i, ContinuousOn (x i) (Icc 0 1))
    (hxzero : ∀ i, x i 0 = 0) (hw : ∀ i, 0 < w i)
    (hbudget : ∀ r, r ∈ Ioc 0 1 → ∀ i,
      |residual r i| + deficit29EdgeRowPoly K S q c p w edges r i <
        w i * S ^ (K + 1) * ((p i + K + 1 : ℕ) : ℝ) * r ^ (p i + K))
    (hode : ∀ i r, r ∈ Ioc 0 1 →
      HasDerivAt (x i)
        (Splice.applyRow q (c r) (fun j => x j r) (edges i) + residual r i) r) :
    ∃ M : ℝ, ∀ i r, r ∈ Icc 0 1 →
      |x i r| ≤ w i * S ^ (K + 1) * r ^ (p i + K + 1) + eps * Real.exp (M * r) := by
  obtain ⟨M,hM⟩ := deficit29_splice_row_abs_bound_exists q c edges hsmooth
  refine ⟨M,?_⟩
  exact deficit29_splice_raw_epsilon_barrier (by norm_num) K S eps M hS heps
    q c edges p x residual w hxcont hxzero hw hM hbudget hode

end
end Landau.Sharp
