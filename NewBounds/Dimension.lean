module

public import NewBounds.Generic
public import NewBounds.Large
public import NewBounds.Compare

@[expose] public section

namespace Landau.High.Better
open Landau.Coordinate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000


variable {d : ℕ}

def denominator (d : ℕ) : ℝ :=
  if d = 3 then 1457/35 else if d = 4 then 790/33 else
  constant d (largeP (qDim d)) (largeTheta (qDim d))

theorem selection (hd : 3 ≤ d) :
    ∃ b p θ : ℝ, Certificate (qDim d) b p θ ∧ denominator d = constant d p θ := by
  by_cases h3 : d = 3
  · subst d
    refine ⟨3/4,2/9,5/8,?_,?_⟩
    · norm_num [qDim]
      exact three
    norm_num [denominator,constant,qDim,k]
  by_cases h4 : d = 4
  · subst d
    refine ⟨3/4,3/5,6/7,?_,?_⟩
    · norm_num [qDim]
      exact four
    norm_num [denominator,constant,qDim,k]
  have hq : 4 ≤ qDim d := by
    have h : (5:ℝ) ≤ d := by exact_mod_cast (by omega : 5 ≤ d)
    unfold qDim
    linarith
  exact ⟨1,_,_,higher hq,by simp [denominator,h3,h4]⟩

theorem positive (hd : 3 ≤ d) : 0 < denominator d := by
  obtain ⟨_,_,_,hc,e⟩ := selection hd
  exact e.symm ▸ constant_pos hd hc

open MeasureTheory Landau.Angular Landau.Velocity

theorem static_rho (hd : 3 ≤ d) {u : Space d → ℝ}
    [IsProbabilityMeasure (law u)] (h : Regular u) (ht : ∑ i, temp u i = (d:ℝ)) :
    phi u (diffusion u) (order d) + 2*production u (diffusion u) (order d) +
      2*(production u (diffusion u) (order d))^2/denominator d ≤
      -(hotMass (diffusion u)/(1-hotMass (diffusion u)))^2/128 := by
  obtain ⟨_,_,_,hc,e⟩ := selection hd
  rw [e]
  exact estimate hd hc h ht

theorem static (hd : 3 ≤ d) : Improved.Static d (denominator d) := by
  intro u hu h ht
  exact (static_rho hd h ht).trans (div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (sq_nonneg _)) (by norm_num))

theorem straddle (hd : 3 ≤ d) : (d:ℝ)+1 ≤ denominator d :=
  Improved.necessary (by omega) (static hd) (positive hd)


end
end Landau.High.Better
