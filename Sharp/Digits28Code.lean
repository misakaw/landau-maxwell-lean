module
public import Sharp.Digits28Mono
@[expose] public section
namespace Landau.Sharp.Digits
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

structure Config where
  base : ℕ
  span : ℕ

structure Code where
  n : ℕ
  value : ℕ

namespace Code

def num (a : ℕ) : Code := ⟨a,a⟩
def add (A B : Code) : Code := ⟨A.n+B.n,A.value+B.value⟩
def mul (A B : Code) : Code := ⟨A.n*B.n,A.value*B.value⟩

variable {c : Config} {x y a b : ℝ} {i j : ℕ} {A B : Code}

def Fits (c : Config) (x y : ℝ) (i : ℕ) (A : Code) (a : ℝ) : Prop :=
  ∃ L : List Exponent, Width L i ∧ A.n = L.length ∧
    A.value = series c.base (c.base^c.span) L ∧ a = series x y L

theorem fits_num (c : Config) (x y : ℝ) (i u : ℕ) : Fits c x y i (num u) u := by
  refine ⟨List.replicate u (0,0),?_,by simp [num],by simp [series_const,num],
    by rw [series_const]⟩
  intro p hp
  rw [(List.mem_replicate.mp hp).2]
  exact Nat.zero_le _

theorem fits_first (c : Config) (x y : ℝ) : Fits c x y 1 ⟨1,c.base⟩ x := by
  refine ⟨[(1,0)],?_,rfl,by simp [series],by simp [series]⟩
  simp [Width]

theorem fits_second (c : Config) (x y : ℝ) : Fits c x y 0 ⟨1,c.base^c.span⟩ y := by
  refine ⟨[(0,1)],?_,rfl,by simp [series],by simp [series]⟩
  simp [Width]

theorem Fits.grow (h : Fits c x y i A a) (he : i ≤ j) : Fits c x y j A a := by
  obtain ⟨L,hl,hL⟩ := h
  exact ⟨L,hl.grow he,hL⟩

theorem Fits.add (h : Fits c x y i A a) (k : Fits c x y i B b) :
    Fits c x y i (A.add B) (a+b) := by
  obtain ⟨L,hl,h₁,h₂,h₃⟩ := h
  obtain ⟨R,hr,h₄,h₅,h₆⟩ := k
  exact ⟨L++R,hl.append hr,by simp [Code.add,h₁,h₄],by rw [series_append,← h₂,← h₅];rfl,
    by rw [series_append,h₃,h₆]⟩

theorem Fits.mul (h : Fits c x y i A a) (k : Fits c x y j B b) :
    Fits c x y (i+j) (A.mul B) (a*b) := by
  obtain ⟨L,hl,h₁,h₂,h₃⟩ := h
  obtain ⟨R,hr,h₄,h₅,h₆⟩ := k
  exact ⟨times L R,hl.times hr,by rw [times_len,← h₁,← h₄];rfl,
    by rw [series_times,← h₂,← h₅];rfl,by rw [series_times,h₃,h₆]⟩

def Accepts (c : Config) (n i : ℕ) (A B : Code) : Bool :=
  decide (i < c.span) && decide (A.n < c.base) && decide (B.n < c.base) &&
    check c.base n A.value B.value

theorem Fits.sound (h : Fits c x y i A a) (k : Fits c x y i B b)
    (hx : 0 ≤ x) (hy : 0 ≤ y) {n : ℕ} (hn : Accepts c n i A B = true) : a ≤ b := by
  obtain ⟨L,hl,h₁,h₂,h₃⟩ := h
  obtain ⟨R,hr,h₄,h₅,h₆⟩ := k
  simp only [Accepts,Bool.and_eq_true,decide_eq_true_eq,h₁,h₂,h₄,h₅,← pack_key] at hn
  have hq := hn.1.1.1
  rw [h₃,h₆,← read_key x y hq hl,← read_key x y hq hr]
  apply read_le _ _ hn.2
  · intro w
    unfold atKey
    positivity
  · simpa using hn.1.1.2
  simpa using hn.1.2

end Code

#print axioms Code.Fits.sound

end
end Landau.Sharp.Digits
