module
public import Sharp.Seed29Wick
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Seed
variable {d : ℕ}

open Landau.Sharp.Dual Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open March (Readout)
open Flex (Mat)
open scoped Matrix
variable {n m : ℕ} {f g : Space d → ℝ} {U : Readout d}
    {A B Q : Mat d} {Y a : Space d} {i j k : Fin d}
variable {F G H : ℝ → ℝ} {t C : ℝ}

theorem variation (ht : 0 ≤ t)
    (hf : ∀ s ∈ Icc 0 t, HasDerivAt F (G s) s)
    (hc : ∀ s ∈ Icc 0 t, |G s| ≤ C) :
    |F t-F 0| ≤ C*t := by
  have he := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := F) (f' := G) (a:=0) (b:=t) (C:=C)
    (fun s hs => (hf s hs).hasDerivWithinAt)
    (fun s hs => by rw [Real.norm_eq_abs]; exact hc s (Ico_subset_Icc_self hs))
    t (right_mem_Icc.mpr ht)
  simpa only [Real.norm_eq_abs,sub_zero] using he

theorem variation₁ (ht : 0 ≤ t) (hc : 0 ≤ C)
    (hf : ∀ s ∈ Icc 0 t, HasDerivAt F (G s) s)
    (hg : ∀ s ∈ Icc 0 t, |G s-G 0| ≤ C*s) :
    |F t-F 0-t*G 0| ≤ C*t^2 := by
  have hl (s : ℝ) (hs : s ∈ Icc 0 t) :
      HasDerivAt (fun x => F x-x*G 0) (G s-G 0) s := by
    simpa using! (hf s hs).sub ((hasDerivAt_id' s).mul_const (G 0))
  have he := variation ht hl fun s hs =>
    (hg s hs).trans (mul_le_mul_of_nonneg_left hs.2 hc)
  simpa only [zero_mul,sub_zero,sub_right_comm (F t) (t*G 0),mul_assoc,sq] using he

theorem variation₂ (ht : 0 ≤ t) (hc : 0 ≤ C)
    (hf : ∀ s ∈ Icc 0 t, HasDerivAt F (G s) s)
    (hg : ∀ s ∈ Icc 0 t, HasDerivAt G (H s) s)
    (hh : ∀ s ∈ Icc 0 t, |H s-H 0| ≤ C*s) :
    |F t-F 0-t*G 0-t^2/2*H 0| ≤ C*t^3 := by
  have hl (s : ℝ) (hs : s ∈ Icc 0 t) :
      HasDerivAt (fun x => F x-x*G 0-x^2/2*H 0) (G s-G 0-s*H 0) s := by
    convert ((hf s hs).sub ((hasDerivAt_id' s).mul_const (G 0))).sub
      ((((hasDerivAt_id' s).pow 2).div_const 2).mul_const (H 0)) using 1
    ring
  have hu (s : ℝ) (hs : s ∈ Icc 0 t) : |G s-G 0-s*H 0| ≤ C*t^2 := by
    have hi : Icc 0 s ⊆ Icc 0 t := Icc_subset_Icc_right hs.2
    exact (variation₁ hs.1 hc (fun u h => hg u (hi h)) (fun u h => hh u (hi h))).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.1 hs.2 2) hc)
  have he := variation ht hl hu
  rw [show F t-t*G 0-t^2/2*H 0-(F 0-0*G 0-0^2/2*H 0) = F t-F 0-t*G 0-t^2/2*H 0 by ring,
    show C*t^2*t = C*t^3 by ring] at he
  exact he

#print axioms variation₂

end Seed
end
end Landau.Sharp
