module
public import Sharp.Crate29Caps
@[expose] public section
namespace Landau.Sharp
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Crate

open Digits
structure Tube where
  code : Poly
  norm : Quota
  err : Quota

namespace Tube

def cap (t : Tube) := t.norm+t.err

def one : Tube := ⟨1,1,0⟩

def mul (t u : Tube) : Tube :=
  ⟨t.code*u.code,t.norm*u.norm,t.err*u.norm+t.cap*u.err⟩

def flip (t : Tube) : Tube := ⟨-t.code,t.norm,t.err⟩

def Hit (c : Config) (x y : ℝ) (t : Tube) (a : ℝ) : Prop :=
  ∃ b, Poly.Holds c x y t.code b ∧ |b| ≤ t.norm.val ∧ |a-b| ≤ t.err.val*y^4

variable {c : Config} {x y a b : ℝ} {t u : Tube}

theorem hit_one (c : Config) (x y : ℝ) : Hit c x y one 1 := by
  refine ⟨1,Poly.holds_one _ _ _,?_,?_⟩
  · simp only [one,Quota.val_one,abs_one,le_refl]
  simp only [one,Quota.val_zero,zero_mul,sub_self,abs_zero,le_refl]

theorem Hit.bound (ht : Hit c x y t a) (hy : 0 ≤ y) (hy₁ : y ≤ 1) :
    |a| ≤ t.cap.val := by
  obtain ⟨z,_,hz,he⟩ := ht
  rw [cap,Quota.val_add,add_comm]
  have h := abs_sub_le a z 0
  rw [sub_zero,sub_zero] at h
  exact h.trans (add_le_add (he.trans
    (mul_le_of_le_one_right t.err.nonneg (pow_le_one₀ hy hy₁))) hz)

theorem Hit.flip (ht : Hit c x y t a) : Hit c x y (Tube.flip t) (-a) := by
  obtain ⟨z,hz,hu,he⟩ := ht
  refine ⟨-z,hz.neg,by simpa only [abs_neg] using! hu,?_⟩
  rw [neg_sub_neg,abs_sub_comm]
  exact he

theorem Hit.mul (ht : Hit c x y t a) (hu : Hit c x y u b) (hy : 0 ≤ y) (hy₁ : y ≤ 1) :
    Hit c x y (t.mul u) (a*b) := by
  have h₀ := ht.bound hy hy₁
  obtain ⟨r,hr,ht₁,ht₂⟩ := ht
  obtain ⟨s,hs,hu₁,hu₂⟩ := hu
  refine ⟨r*s,hr.mul hs,?_,?_⟩
  · change |r*s| ≤ (t.norm*u.norm).val
    rw [Quota.val_mul,abs_mul]
    exact mul_le_mul ht₁ hu₁ (abs_nonneg _) t.norm.nonneg
  change _ ≤ (t.err*u.norm+t.cap*u.err).val*y^4
  rw [Quota.val_add,Quota.val_mul,Quota.val_mul]
  rw [show a*b-r*s=(a-r)*s+a*(b-s) by ring,
    show (t.err.val*u.norm.val+t.cap.val*u.err.val)*y^4 =
      t.err.val*y^4*u.norm.val+t.cap.val*(u.err.val*y^4) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul ht₂ hu₁ (abs_nonneg _)
    (mul_nonneg t.err.nonneg (by positivity)))
    (mul_le_mul h₀ hu₂ (abs_nonneg _) t.cap.nonneg)

#print axioms Hit.mul
end Tube

end Crate
end
end Landau.Sharp
