module
public import Sharp.Digits28Peel
@[expose] public section
namespace Landau.Sharp.Digits
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

abbrev Exponent := ℕ × ℕ

def series {α : Type} [CommSemiring α] (x y : α) : List Exponent → α
  | [] => 0
  | p::L => x^p.1*y^p.2 + series x y L

def times (L R : List Exponent) : List Exponent :=
  L.flatMap fun p => R.map fun q => (p.1+q.1,p.2+q.2)

def Width (L : List Exponent) (w : ℕ) : Prop :=
  ∀ p ∈ L, p.1 ≤ w

theorem Width.grow {L : List Exponent} {a b : ℕ} (h : Width L a) (hab : a ≤ b) :
    Width L b := fun p hp => (h p hp).trans hab

theorem Width.append {L R : List Exponent} {a : ℕ} (h : Width L a) (k : Width R a) :
    Width (L ++ R) a := fun p hp => (List.mem_append.mp hp).elim (h p) (k p)

theorem Width.times {L R : List Exponent} {a b : ℕ} (h : Width L a) (k : Width R b) :
    Width (times L R) (a+b) := by
  intro p hp
  obtain ⟨u,hu,ht⟩ := List.mem_flatMap.mp hp
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ht
  exact Nat.add_le_add (h u hu) (k v hv)

theorem times_len (L R : List Exponent) :
    (times L R).length = L.length*R.length := by
  unfold times
  induction L with
  | nil => simp
  | cons p L ih => simp [ih,Nat.add_mul,Nat.add_comm]

variable {α : Type} [CommSemiring α]

theorem series_append (x y : α) (L R : List Exponent) :
    series x y (L++R) = series x y L + series x y R := by
  induction L with
  | nil => simp [series]
  | cons p L ih => simp [series,ih,add_assoc]

theorem series_shift (x y : α) (p : Exponent) (L : List Exponent) :
    series x y (L.map fun q => (p.1+q.1,p.2+q.2)) = x^p.1*y^p.2*series x y L := by
  induction L with
  | nil => simp [series]
  | cons q L ih =>
    rw [List.map_cons,series,ih,series,pow_add,pow_add]
    ring

theorem series_times (x y : α) (L R : List Exponent) :
    series x y (times L R) = series x y L * series x y R := by
  unfold times
  induction L with
  | nil => simp [series]
  | cons p L ih =>
    rw [List.flatMap_cons,series_append,series_shift,ih,series,add_mul]

theorem series_const (x y : α) (n : ℕ) :
    series x y (List.replicate n (0,0)) = (n:α) := by
  induction n with
  | zero => simp [series]
  | succ n ih => simp [List.replicate_succ,series,ih,add_comm]

def key (w : ℕ) (p : Exponent) := p.1 + w*p.2

def atKey (x y : ℝ) (w i : ℕ) := x^(i%w)*y^(i/w)

theorem pack_key (b w : ℕ) (L : List Exponent) :
    pack b (L.map (key w)) = series b (b^w) L := by
  induction L with
  | nil => rfl
  | cons p L ih => rw [List.map_cons,pack,ih,series,key,pow_add,pow_mul]

theorem read_key (x y : ℝ) {w q : ℕ} (hq : q < w) {L : List Exponent} (h : Width L q) :
    readAt (atKey x y w) (L.map (key w)) = series x y L := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    have hp := lt_of_le_of_lt (h p List.mem_cons_self) hq
    rw [List.map_cons,readAt,ih (fun r hr => h r (List.mem_cons_of_mem p hr)),series]
    rw [atKey,key,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hp,
      Nat.add_mul_div_left _ _ (by omega : 0 < w),Nat.div_eq_of_lt hp,zero_add]

#print axioms series_times
#print axioms read_key

end
end Landau.Sharp.Digits
