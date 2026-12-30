module
public import Sharp.Facet29Eval
public import Sharp.Facet29Track
public import Sharp.Facet29Clear
@[expose] public section
namespace Landau.Sharp
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Facet

open Crate (Quota)
open Digits.Vector (Expr)
open Quarry (Index Param)
open Market (Window box)
variable {j t v r s : ℝ}

open Set
open Digits.Vector (Radix)
variable {m : Datum ℝ} {i : Index}

def Checked := ∀ (b : Bool) (i : Index), i.val < 12 → ∃ c : Radix, sufficient b i c = true

theorem contain (ha : Checked) (hj : j ∈ Icc (0:ℝ) (1/3))
    (ht : t ∈ Icc (0:ℝ) (103/1000)) (hv : v ∈ Icc (0:ℝ) (1/8))
    (hm : Matching j t v chart m) (hd : 0 < m.den i) (hi : i.val < 12) :
    (box i).fits (6*j-1) (params m i) := by
  obtain ⟨hn,he⟩ := hm.terms i
  obtain ⟨_,hl⟩ := ha false i hi
  obtain ⟨_,hu⟩ := ha true i hi
  have low := hn.sub ((tracks_line hj (box i) false t v).mul he)
  have up := ((tracks_line hj (box i) true t v).mul he).sub hn
  have h₀ := enough hl hj ht hv low
  have h₁ := enough hu hj ht hv up
  simp only [Bool.false_eq_true,↓reduceIte] at h₀ h₁
  rw [Window.fits,params,abs_le]
  constructor
  · rw [le_sub_iff_add_le,le_div_iff₀ hd]
    linarith only [h₀]
  rw [sub_le_iff_le_add,div_le_iff₀ hd]
  linarith only [h₁]

theorem boxes (ha : Checked) (hj : j ∈ Icc (0:ℝ) (1/3))
    (ht : t ∈ Icc (0:ℝ) (103/1000)) (hv : v ∈ Icc (0:ℝ) (1/8))
    (hm : Matching j t v chart m) (hu : 0 < m.u) (hh : 0 < m.J)
    (hb : 0 < m.B) (hc : 0 < m.C) (ha' : m.a = 2/5) :
    Market.Within (params m) (6*j-1) := by
  intro i
  by_cases hi : i.val < 12
  · refine contain ha hj ht hv hm ?_ hi
    simp only [Datum.den,Datum.G,Datum.E]
    split
    · positivity
    split
    · positivity
    exact hu
  have : i = 12 := by exact Fin.ext (by change (i:ℕ) = 12; have h := i.isLt; change (i:ℕ)<13 at h;omega)
  subst i
  have he : params m 12 = -(2/5) := by
    change -(m.a*m.u)/m.u = _
    rw [ha',neg_div,mul_div_cancel_right₀ _ hu.ne']
  rw [he]
  norm_num [box,Window.fits,Window.half,Window.center]

#print axioms boxes

end Facet
end
end Landau.Sharp
