module
public import Sharp.Pearl29Volume
public import Sharp.Lyre29Dense
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Pearl
variable {d : ℕ}

open Landau.Velocity.LocalLimit Landau.Velocity.Atom Landau.Angular Landau.Sharp.Dual
open Glide
variable {k : Fin d} {n : ℕ} {g f z p q w : Space d → ℝ}
  {F P : ℕ → Space d → ℝ} {R : ℕ → Packet d} {μ : Measure (Space d)}
  {a b t u c r s L M K B : ℝ}

theorem norm_difference (hp : MemLp p 2 μ) (hz : MemLp z 2 μ) :
    ‖hp.toLp p-hz.toLp z‖^2 = ∫ x, (p x-z x)^2 ∂μ := by
  have hd : MemLp (fun x => p x-z x) 2 μ := hp.sub hz
  have hx : hp.toLp p - hz.toLp z = hd.toLp _ := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub (hp.toLp p) (hz.toLp z),hp.coeFn_toLp,
      hz.coeFn_toLp,hd.coeFn_toLp] with x h₁ h₂ h₃ h₄
    rw [h₁,Pi.sub_apply,h₂,h₃,h₄]
  rw [hx,toLp_norm_sq]

theorem square_bound (hg : Density g) (hp : MemLp p 2 (densityMeasure g))
    (hz : MemLp z 2 (densityMeasure g)) (he : ‖hp.toLp p-hz.toLp z‖^2 ≤ s) :
    Bound (loss g p z) s := by
  have hd : MemLp (fun x => p x-z x) 2 (densityMeasure g) := hp.sub hz
  have hi := (memLp_two_iff_integrable_sq hd.aestronglyMeasurable).mp hd
  rw [norm_difference,hg.integral_formula] at he
  exact ⟨hg.integrable_iff.mp hi,he⟩

theorem approx (hc : Lyre.Determinate d)
    (hm : Chime.Moments (densityMeasure g)) (ht : Lyre.Light (densityMeasure g))
    (hg : Density g) (hw : Continuous w) (hb : ∀ x, |w x| ≤ B) (ha : 0 < a)
    [IsProbabilityMeasure (densityMeasure g)] :
    ∃ n z, Poly n z ∧ Bound (loss g w z) a := by
  have hp : MemLp w 2 (densityMeasure g) :=
    (memLp_const B).mono hw.aestronglyMeasurable (ae_of_all _ fun x =>
      by rw [Real.norm_eq_abs,Real.norm_eq_abs]; exact (hb x).trans (le_abs_self _))
  obtain ⟨n,z,hz,hl,he,_⟩ := Lyre.approximate hc hm ht hp 0 ha
  exact ⟨n,z,hz,square_bound hg hp hl he⟩

theorem twice (hf : Density f) (hp : Continuous p) (hz : Continuous z)
    (hw : Bound (loss f p w) a) (he : Bound (loss f w z) a) :
    Bound (loss f p z) (4*a) := by
  have hb := (hw.add he).scale (show (0:ℝ) ≤ 2 by norm_num)
  rw [show (2:ℝ)*(a+a)=4*a by ring] at hb
  refine hb.mono (hf.1.aestronglyMeasurable.mul
    ((hp.sub hz).pow 2).aestronglyMeasurable)
    (fun x => mul_nonneg (hf.2 x) (sq_nonneg _)) fun x => ?_
  have hi : (p x-z x)^2 ≤ 2*((p x-w x)^2+(w x-z x)^2) := by
    linarith only [sq_nonneg (p x-2*w x+z x)]
  exact (mul_le_mul_of_nonneg_left hi (hf.2 x)).trans_eq (by unfold loss; ring)

#print axioms approx
#print axioms twice

end Pearl
end
end Landau.Sharp
