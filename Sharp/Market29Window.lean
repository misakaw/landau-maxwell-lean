module
public import Sharp.Crate29Weight
public import Sharp.Quarry29Invoice
@[expose] public section
namespace Landau.Sharp
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Market

open Quarry (Index Param Part bill meanParts covParts)
open Crate (Poly Quota Record config)
open Splice (ID)
variable {x y a b : ℝ} {z p : Param}

/-- Coefficients of the center and the radius are in units of
1/600. The dimension coordinate is x = 6/(d-1) - 1. -/
structure Window where
  mid : ℤ
  slope : ℤ
  rad : ℕ

def box : Index → Window
  | 0 => ⟨564,0,42⟩
  | 1 => ⟨-27,0,33⟩
  | 2 => ⟨-540,0,66⟩
  | 3 => ⟨564,0,42⟩
  | 4 => ⟨-15,-150,87⟩
  | 5 => ⟨-569,-50,51⟩
  | 6 => ⟨603,0,15⟩
  | 7 => ⟨-817,50,63⟩
  | 8 => ⟨570,0,36⟩
  | 9 => ⟨-537,0,69⟩
  | 10 => ⟨-30,0,36⟩
  | 11 => ⟨612,0,18⟩
  | 12 => ⟨-240,0,0⟩

namespace Window

def center (w : Window) (x : ℝ) := (w.mid+x*w.slope)/600
def half (w : Window) := (w.rad:ℝ)/600
def val (w : Window) (x z : ℝ) := w.center x+w.half*z
def fits (w : Window) (x t : ℝ) := |t-w.center x| ≤ w.half

def price (w : Window) := Quota.frac (w.mid.natAbs+w.slope.natAbs+w.rad) 600
def radius (w : Window) := Quota.frac w.rad 600
def code (w : Window) :=
  Poly.scale (Quota.frac 1 600) (Poly.numZ w.mid+Poly.X config*Poly.numZ w.slope)

theorem radius_val (w : Window) : w.radius.val = w.half := by
  rw [radius,Quota.val_frac _ (by decide),half,Nat.cast_ofNat]

theorem encode (w : Window) (x y : ℝ) : Poly.Holds config x y w.code (w.center x) := by
  have h := ((Poly.holds_numZ config x y w.mid).add ((Poly.holds_X config x y).mul
    (Poly.holds_numZ config x y w.slope))).scale (Quota.frac 1 600)
  rw [Quota.val_frac _ (by decide),Nat.cast_one,Nat.cast_ofNat,one_div,inv_mul_eq_div] at h
  exact h

theorem bounded (w : Window) {r : ℝ} (hx : |x| ≤ 1) (hr : |r| ≤ 1) :
    |w.val x r| ≤ w.price.val := by
  have h (s : ℤ) : (↑s.natAbs:ℝ) = |(s:ℝ)| := by
    rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
  have hd : 0 ≤ (w.rad:ℝ) := by positivity
  rw [price,Quota.val_frac _ (by decide),Nat.cast_add,Nat.cast_add,
    Nat.cast_ofNat,h,h,val,center,half]
  refine (abs_add_le _ _).trans ?_
  rw [abs_div,abs_mul,abs_div,abs_of_nonneg hd,abs_of_pos (by norm_num : (0:ℝ)<600)]
  have hv := abs_add_le (w.mid:ℝ) (x*w.slope)
  rw [abs_mul] at hv
  linarith only [hv,mul_le_mul_of_nonneg_right hx (abs_nonneg (w.slope:ℝ)),
    mul_le_mul_of_nonneg_left hr hd]

theorem realize {w : Window} (h : w.fits x a) : ∃ r : ℝ, |r| ≤ 1 ∧ a = w.val x r := by
  unfold fits at h
  rcases (abs_nonneg _).trans h |>.eq_or_lt with hv|hv
  · rw [← hv,abs_nonpos_iff,sub_eq_zero] at h
    exact ⟨0,by simp,by simp [val,h]⟩
  refine ⟨(a-w.center x)/w.half,?_,?_⟩
  · rw [abs_div,abs_of_pos hv,div_le_one hv]
    exact h
  rw [val,mul_div_cancel₀ _ hv.ne',add_sub_cancel]

end Window

def Within (p : Param) (x : ℝ) := ∀ i, (box i).fits x (p i)
def Gives (p : Param) (x : ℝ) (z : Param) :=
  (∀ i, |z i| ≤ 1) ∧ ∀ i, p i = (box i).val x (z i)

theorem Within.gives (h : Within p x) : ∃ z, Gives p x z := by
  choose z hz hv using (fun i => Window.realize (h i))
  exact ⟨z,hz,hv⟩

#print axioms Within.gives

end Market
end
end Landau.Sharp
