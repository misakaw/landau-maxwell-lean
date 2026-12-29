module
public import Sharp.Pack29Mono
@[expose] public section
namespace Landau.Sharp.Digits.Vector
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

structure Radix where
  bits : ℕ
  p : ℕ
  q : ℕ
  r : ℕ

def key (c : Radix) (p : Exponent) :=
  p.1+c.p*(p.2.1+c.q*(p.2.2.1+c.r*p.2.2.2))

def atKey (x y z w : ℝ) (c : Radix) (i : ℕ) :=
  x^(i%c.p)*y^(i/c.p%c.q)*z^(i/c.p/c.q%c.r)*w^(i/c.p/c.q/c.r)

def Within (c : Radix) (p : Exponent) : Prop :=
  p.1 < c.p ∧ p.2.1 < c.q ∧ p.2.2.1 < c.r

def encoded (c : Radix) (L : List Exponent) :=
  let b := base c.bits
  series b (b^c.p) ((b^c.p)^c.q) (((b^c.p)^c.q)^c.r) L

theorem packed (c : Radix) (L : List Exponent) :
    pack (base c.bits) (L.map (key c)) = encoded c L := by
  unfold encoded
  dsimp only
  induction L with
  | nil => rfl
  | cons p L ih =>
    rw [List.map_cons,pack,ih,series]
    simp only [key,pow_add,pow_mul]
    ring

theorem decoded (c : Radix) (x y z w : ℝ) {q : Exponent} (hq : Within c q)
    {L : List Exponent} (h : Width L q) :
    readAt (atKey x y z w c) (L.map (key c)) = series x y z w L := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    have hp := h p List.mem_cons_self
    have h₁ := hp.1.trans_lt hq.1
    have h₂ := hp.2.1.trans_lt hq.2.1
    have h₃ := hp.2.2.1.trans_lt hq.2.2
    rw [List.map_cons,readAt,ih (fun r hr => h r (List.mem_cons_of_mem p hr)),series]
    simp only [atKey,key,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h₁,Nat.mod_eq_of_lt h₂,
      Nat.mod_eq_of_lt h₃,Nat.add_mul_div_left _ _ (by omega : 0 < c.p),
      Nat.add_mul_div_left _ _ (by omega : 0 < c.q),Nat.add_mul_div_left _ _ (by omega : 0 < c.r),
      Nat.div_eq_of_lt h₁,Nat.div_eq_of_lt h₂,Nat.div_eq_of_lt h₃,zero_add]

#print axioms decoded

end
end Landau.Sharp.Digits.Vector
