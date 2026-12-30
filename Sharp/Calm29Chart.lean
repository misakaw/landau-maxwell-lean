module
public import Sharp.Calm29Harmonic
public import Sharp.Calm29Table
public import Sharp.Rill29Profile
public import Sharp.Crate29Gauge
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Calm
variable {d : ℕ}

open Rill (β Y W R)
open Arch (cutoff)
open Landau.Sharp.Dual Dual.SplitHeat Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open Landau.Velocity.Walk
open BeamModel (beta)
open Crate (radius axis)
variable {t u S r j : ℝ}

open Crate (toll Chart normalized grade)
open Splice (letter Letter)
open Rill (profile wave waveDot)

def scalar (d : ℕ) (t : ℝ) : Letter → ℝ
  | .S => t
  | .B => β d t
  | .B₁ => (1-beta d)*(β d t)^2
  | .L => t*β d t
  | .L₁ => (β d t)^2
  | .H => R d t/t
  | .H₁ => (t*(β d t*(R d t+W d t))-R d t)/t^2

theorem rescale (d : ℕ) (hs : 0 < S) (hr : 0 < r) (l : Letter) :
    normalized (profile d S r) r l = scalar d (r*S) l := by
  cases l <;> simp only [normalized,grade,letter,Rill.profile,wave,waveDot,scalar] <;>
    field_simp

theorem price (hd : 4 ≤ d) (ht : t ∈ Ioc (0:ℝ) (1/9)) (l : Letter) :
    |scalar d t l-(axis l).val (6*beta d-1) (t/radius)| ≤ (toll l:ℝ)*t^4 := by
  have hj := (Rectangle.small hd).1
  have hb : 1-beta d ∈ Icc (0:ℝ) 1 := ⟨(Arch.gap hd).le, by linarith⟩
  have hv := cut_pos hd (Ioc_subset_Icc_self ht)
  obtain ⟨hB,hL,hL',hB'⟩ := geometric hb (Ioc_subset_Icc_self ht) (Rill.β_pos hv)
    (Rill.cancel hv)
  obtain ⟨hH,hH'⟩ := estimateH hd ht
  cases l <;> simp only [scalar,toll,tableS,tableB,tableL,tableB₁,tableL₁,
    Nat.cast_ofNat,Nat.cast_zero]
  · simp
  · exact hB
  · exact hB'
  · exact hL
  · exact hL'
  · exact hH
  · exact hH'

theorem center_bound (hd : 4 ≤ d) : |6*beta d-1| ≤ 1 := by
  obtain ⟨hl,hu⟩ := Rectangle.small hd
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem chart (hd : 4 ≤ d) (hs : S ∈ Ioc (0:ℝ) radius) (hr : r ∈ Ioc (0:ℝ) 1) :
    Chart (beta d) (6*beta d-1) (S/radius*r) r (profile d S r) := by
  have hp : 0 < radius := by norm_num [radius]
  have ht : r*S ∈ Ioc (0:ℝ) radius :=
    ⟨mul_pos hr.1 hs.1,(mul_le_of_le_one_left hs.1.le hr.2).trans hs.2⟩
  have hy : S/radius*r = r*S/radius := by ring
  rw [hy]
  refine ⟨⟨center_bound hd,div_nonneg ht.1.le hp.le,(div_le_one hp).mpr ht.2,hr.1,?_⟩,
    rfl, (Rectangle.small hd).1,(Rectangle.small hd).2⟩
  intro l
  rw [rescale d hs.1 hr.1,mul_assoc,← mul_pow,mul_div_cancel₀ _ hp.ne']
  exact price hd ⟨ht.1,ht.2.trans (by norm_num [radius])⟩ l

#print axioms chart

end Calm
end
end Landau.Sharp
