module
public import Sharp.Aperture29Rill
public import Sharp.Aperture29Scalars
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open Dual.SplitHeat
open scoped ENNReal Interval Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Aperture
open Rill
variable {d : ℕ} {l ξ : ℝ}

theorem rill_frame_hot_scale (hd : 4 ≤ d) (hl : l ∈ Icc (0:ℝ) 1)
    (hξ : ξ ∈ Ioo (0:ℝ) 1) :
    (Rill.frame d l ξ 1).m * Vista.chartUnit d (l*ξ) (Arch.time ξ)^2 =
      bandClock d (l*ξ) (Arch.time ξ) := by
  let t := Arch.time ξ
  let S := Intrinsic.width d ξ
  have ht : 0 < t := by dsimp [t]; exact Arch.time_pos hξ
  have hscale : scale t = ξ := by dsimp [t]; exact Arch.scale_time hξ.2
  have hδ : l*ξ ∈ Icc (0:ℝ) (scale t) := by
    rw [hscale]
    exact ⟨mul_nonneg hl.1 hξ.1.le, mul_le_of_le_one_left hξ.1.le hl.2⟩
  have hS : S = Vista.clock (Dual.SplitHeat.BeamModel.beta d) t := by
    dsimp [S, t]
    rfl
  have hbase := Intrinsic.baseVar_eq hd hξ l
  have hS' : Intrinsic.width d ξ = Vista.clock (Dual.SplitHeat.BeamModel.beta d) t := by
    dsimp [t]
    rfl
  rw [show Arch.time ξ = t by rfl, hS'] at hbase
  have hnf := (Vista.norm_bounds hd ht hδ).2.1
  have hbase' : Intrinsic.baseVar d l ξ = Vista.normFactor d (l*ξ) t ^ 2 := by
    rw [hbase]
    have hc : Vista.clock (Dual.SplitHeat.BeamModel.beta d) t ≠ 0 :=
      (Arch.clock_pos hd ht).ne'
    have hdamp : Vista.damp (1+Dual.SplitHeat.BeamModel.beta d) t ≠ 0 :=
      (Vista.damp_pos _ _).ne'
    field_simp [hc, hdamp] at hnf ⊢
    nlinarith [hnf]
  have hchart : Vista.chartUnit d (l*ξ) t ^ 2 =
      (1-ξ)^2 * Intrinsic.baseVar d l ξ * S^2 := by
    rw [Vista.chartUnit, hscale, hbase', hS]
    ring
  have hy : (Rill.Y d S)^2 * (1-ξ)^2 = 1 := by
    have h := Rill.y_damp d S
    rw [Rill.timed hd ξ, show (2:ℝ) = 1+1 by norm_num,
      ← Vista.damp_add, Vista.damp_one, hscale] at h
    calc
      (Rill.Y d S)^2 * (1-ξ)^2 = (Rill.Y d S)^2 * ((1-ξ)*(1-ξ)) := by ring
      _ = 1 := by simpa [S, t] using h
  have hG : Rill.G d S = (Rill.Y d S)^2 * ξ := by
    rw [Rill.travel, Rill.timed hd ξ, hscale]
  have hR : Rill.R d S = (Rill.Y d S)^2 * Chord.driftWidth d t := by
    rw [Rill.drift hd, Rill.timed hd ξ]
  have hSpos : S ≠ 0 := (Intrinsic.width_pos hd hξ).ne'
  have hbpos : Intrinsic.baseVar d l ξ ≠ 0 :=
    (Intrinsic.baseVar_pos hd hl (Ioo_subset_Ico_self hξ)).ne'
  change Rill.hot d l ξ 1 * Vista.chartUnit d (l*ξ) (Arch.time ξ)^2 = _
  rw [show Arch.time ξ = t by rfl]
  rw [Rill.hot]
  simp only [one_mul, Rill.A]
  rw [hG, hR, hchart]
  have hlast : ξ-(1-l*ξ)*Chord.driftWidth d t = bandClock d (l*ξ) t := by
    rw [← hscale]
    simp only [bandClock, Chord.driftWidth, scale, fisherClock]
    ring
  calc
    (((Rill.Y d S)^2*ξ-(1-l*ξ)*((Rill.Y d S)^2*Chord.driftWidth d t)) /
        (Intrinsic.baseVar d l ξ*S^2)) *
        ((1-ξ)^2*Intrinsic.baseVar d l ξ*S^2) =
      (Rill.Y d S)^2*(1-ξ)^2 *
        (ξ-(1-l*ξ)*Chord.driftWidth d t) := by
          field_simp [hbpos, hSpos]
    _ = bandClock d (l*ξ) t := by simp [hy, hlast]

theorem rill_strip_precision_main_block {q : ℕ} {T δ v ξ : ℝ}
    (hStrip : Vista.Strip (q+1) T δ v)
    (hξ : ξ ∈ Ioc (0:ℝ) (scale T)) (k : Fin (q+1)) (x : Sill.State q) :
    let f := Rill.frame (q+1) (δ/scale T) ξ 1
    Hinge.precision k T δ ξ (f.main k 1 x) =
      SingleAxis.block k
        ((1-f.S*f.N*Sill.tr x.C)/f.m)
        (fun i => -(f.N/f.m)*x.R i)
        (fun i j => Sill.diag i j+(f.N*f.B/f.m)*x.C i j) := by
  let d := q+1
  let l := δ/scale T
  let f := Rill.frame d l ξ 1
  have hd : 4 ≤ d := by dsimp [d]; exact hStrip.dim
  have hT : 0 < T := hStrip.time
  have hξ' : ξ ∈ Ioo (0:ℝ) 1 := by
    refine ⟨hξ.1, ?_⟩
    exact lt_of_le_of_lt hξ.2 (lt_of_le_of_lt hStrip.short (by norm_num))
  obtain ⟨hδpos,hδle⟩ := hStrip.range
  have hδ : δ ∈ Icc (0:ℝ) (scale T) := ⟨hδpos.le,hδle⟩
  have hsT : 0 < scale T := Rectangle.positive hT
  have hl : l ∈ Icc (0:ℝ) 1 := by
    dsimp [l]
    exact ⟨div_nonneg hδpos.le hsT.le,
      (div_le_one hsT).2 hδle⟩
  have htime : 0 < Arch.time ξ := Arch.time_pos hξ'
  have hamount : Arch.amount T δ ξ = l*ξ := by rfl
  have hδξ : Arch.amount T δ ξ ∈ Icc (0:ℝ) (scale (Arch.time ξ)) :=
    Arch.amount_mem hT hδ hξ'
  have hy : ξ ≤ 1/10 := le_trans hξ.2 hStrip.short
  have hWidth := Arch.widths hd hT hδ hξ' hy
  have hcap : 0 < Vista.cap d (Arch.amount T δ ξ) (Arch.time ξ) :=
    hWidth.1.trans_le hWidth.2
  have hLow : Keel.low d T δ ξ ≠ 0 := by
    have hp := hWidth.1
    change bandClock d (Arch.amount T δ ξ) (Arch.time ξ) ≠ 0
    exact hp.ne'
  have hHigh : Keel.high d T δ ξ ≠ 0 := by
    change Vista.cap d (Arch.amount T δ ξ) (Arch.time ξ) ≠ 0
    exact hcap.ne'
  let u := Vista.chartUnit d (Arch.amount T δ ξ) (Arch.time ξ)
  let w := Real.sqrt (Keel.high d T δ ξ)
  have hu : u ≠ 0 := by
    dsimp [u]
    exact (Vista.unit_pos hd htime hδξ).ne'
  have hv : w^2 = Keel.high d T δ ξ := by
    dsimp [w]
    exact Real.sq_sqrt hcap.le
  have hsH : LimitCost.scales k T δ ξ k = u := by
    dsimp [u, LimitCost.scales]
    simp [Arch.units, d]
  have hsC : ∀ i, LimitCost.scales k T δ ξ (k.succAbove i) = w := by
    intro i
    dsimp [w, LimitCost.scales]
    simp [Arch.units, Fin.succAbove_ne, Keel.high, d]
  have hm : f.m*u^2 = Keel.low d T δ ξ := by
    have he := rill_frame_hot_scale hd hl hξ'
    simpa [f, u, l, Arch.amount, Keel.low] using he
  have hB : f.B*u^2 = f.S*Keel.high d T δ ξ := by
    have he := rill_frame_speed_scale hd hl hξ'
    simpa [f, u, l, Arch.amount, Keel.high] using he
  have hb : f.b = 1 := by
    dsimp [f]
    exact rill_frame_cold_one hd hl hξ'
  obtain ⟨hHot0,hHotC,hHC0,hHC1,hCH0,hCH1,hCC0,hCC1⟩ :=
    precision_scalars_of_core (q:=q) (k:=k) f T δ ξ u w hLow hHigh hu
      hsH hsC hv hm hB hb
  simpa [f] using
    (Aperture.precision_main_block (q:=q) (k:=k) f x T δ ξ
      hHot0 hHotC hHC0 hHC1 hCH0 hCH1 hCC0 hCC1)

end Aperture
end
end Landau.Sharp
