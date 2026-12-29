module
public import Sharp.Pack29Read
@[expose] public section
namespace Landau.Sharp.Digits.Vector
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

abbrev Exponent := ℕ × ℕ × ℕ × ℕ

def series {α : Type} [CommSemiring α] (x y z w : α) : List Exponent → α
  | [] => 0
  | p::L => x^p.1*y^p.2.1*z^p.2.2.1*w^p.2.2.2 + series x y z w L

def times (L R : List Exponent) : List Exponent :=
  L.flatMap fun p => R.map fun q => p+q

def Width (L : List Exponent) (w : Exponent) : Prop :=
  ∀ p ∈ L, p ≤ w

theorem Width.grow {L : List Exponent} {a b : Exponent} (h : Width L a) (hab : a ≤ b) :
    Width L b := fun p hp => (h p hp).trans hab

theorem Width.append {L R : List Exponent} {a : Exponent} (h : Width L a) (k : Width R a) :
    Width (L ++ R) a := fun p hp => (List.mem_append.mp hp).elim (h p) (k p)

theorem Width.times {L R : List Exponent} {a b : Exponent} (h : Width L a) (k : Width R b) :
    Width (times L R) (a+b) := by
  intro p hp
  obtain ⟨u,hu,ht⟩ := List.mem_flatMap.mp hp
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ht
  have hs := h u hu
  have ht := k v hv
  exact ⟨Nat.add_le_add hs.1 ht.1,Nat.add_le_add hs.2.1 ht.2.1,
    Nat.add_le_add hs.2.2.1 ht.2.2.1,Nat.add_le_add hs.2.2.2 ht.2.2.2⟩

theorem times_len (L R : List Exponent) :
    (times L R).length = L.length*R.length := by
  unfold times
  induction L with
  | nil => simp
  | cons p L ih => simp [ih,Nat.add_mul,Nat.add_comm]

variable {α : Type} [CommSemiring α]

theorem series_append (x y z w : α) (L R : List Exponent) :
    series x y z w (L++R) = series x y z w L + series x y z w R := by
  induction L with
  | nil => simp [series]
  | cons p L ih => simp [series,ih,add_assoc]

theorem series_shift (x y z w : α) (p : Exponent) (L : List Exponent) :
    series x y z w (L.map fun q => p+q) = x^p.1*y^p.2.1*z^p.2.2.1*w^p.2.2.2*series x y z w L := by
  induction L with
  | nil => simp [series]
  | cons q L ih =>
    rw [List.map_cons,series,ih,series]
    simp only [Prod.fst_add,Prod.snd_add,pow_add]
    ring

theorem series_times (x y z w : α) (L R : List Exponent) :
    series x y z w (times L R) = series x y z w L * series x y z w R := by
  unfold times
  induction L with
  | nil => simp [series]
  | cons p L ih =>
    rw [List.flatMap_cons,series_append,series_shift,ih,series,add_mul]

theorem series_const (x y z w : α) (n : ℕ) :
    series x y z w (List.replicate n (0,0,0,0)) = (n:α) := by
  induction n with
  | zero => simp [series]
  | succ n ih => simp [List.replicate_succ,series,ih,add_comm]

#print axioms series_times

end
end Landau.Sharp.Digits.Vector
