module
public import Sharp.LatticeFlow29Expansion
public import Sharp.Loom29Map
public import Sharp.Loom29Tensor
@[expose] public section
namespace Landau.Sharp
open Set Filter Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace LatticeFlow

open Loom (Row Slots Table quadratic atWord applyTo first rest eye drift pair)
variable {κ ι Ω σ : Type} {n : ℕ}
  {x a b : Row κ} {f : κ → ℝ → ℝ}

theorem Expansion.list (h : ∀ i, Expansion (f i) (x i) (a i) (b i)) (l : List κ) :
    Expansion (fun s => (l.map (fun i => f i s)).prod) (l.map x).prod
      (first x a l) (rest x a b 0 l) := by
  induction l with
  | nil => simpa [first,rest] using Expansion.const 1
  | cons i l ih =>
    simp only [List.map_cons,List.prod_cons,first,rest,Loom.shift,zero_mul,add_zero]
    exact (h i).mul ih

theorem Expansion.prod [Fintype κ] (h : ∀ i, Expansion (f i) (x i) (a i) (b i)) :
    Expansion (fun s => ∏ i, f i s) (∏ i, x i)
      (first x a Finset.univ.toList) (rest x a b 0 Finset.univ.toList) := by
  simpa only [Finset.prod_map_toList] using Expansion.list h Finset.univ.toList

theorem deriv_list {g : κ → ℝ → ℝ} {t : ℝ} (h : ∀ i, HasDerivAt (g i) (a i) t)
    (l : List κ) :
    HasDerivAt (fun s => (l.map (fun i => g i s)).prod)
      (first (fun i => g i t) a l) t := by
  induction l with
  | nil => simpa [first] using hasDerivAt_const t (1:ℝ)
  | cons i l ih =>
    simp only [List.map_cons,List.prod_cons,first]
    exact (h i).mul ih

theorem deriv_prod [Fintype κ] {g : κ → ℝ → ℝ} {t : ℝ}
    (h : ∀ i, HasDerivAt (g i) (a i) t) :
    HasDerivAt (fun s => ∏ i, g i s) (first (fun i => g i t) a Finset.univ.toList) t := by
  simpa only [Finset.prod_map_toList] using deriv_list h Finset.univ.toList

theorem quadratic_add (x a b : Row κ) (Q : Table κ) (l : List κ) :
    quadratic x (fun i => a i+b i) Q l = quadratic x a Q l + first x b l := by
  induction l with
  | nil => simp [quadratic,first]
  | cons i l ih =>
    rw [quadratic,quadratic,ih]
    simp only [first]
    ring

variable [Fintype ι] [DecidableEq ι]

def slot (a b : Slots ι n) (x : Row ι) (P Q : Table ι) :=
  rest (fun i => eye (a i) (b i)) (fun i => P (a i) (b i))
    (fun i => Q (a i) (b i)) 0 Finset.univ.toList * atWord n x b

theorem multiplier (x : Row ι) (P Q : Table ι) (a : Slots ι n) :
    ∑ b, slot a b x P Q =
      rest (fun i => x (a i)) (fun i => applyTo P x (a i))
        (fun i => applyTo Q x (a i)) 0 Finset.univ.toList := by
  let F := fun b : Slots ι n => fun t : ℝ => Loom.power n (Loom.step t P Q) a b
  let L := fun b : Slots ι n => first (fun i => eye (a i) (b i))
    (fun i => P (a i) (b i)) Finset.univ.toList
  have h (b : Slots ι n) : Expansion (fun t => F b t * atWord n x b)
      (Loom.power n eye a b * atWord n x b) (L b * atWord n x b) (slot a b x P Q) := by
    have he (i : Fin n) : Expansion (fun t => Loom.step t P Q (a i) (b i))
        (eye (a i) (b i)) (P (a i) (b i)) (Q (a i) (b i)) := by
      refine ⟨fun _ => Q (a i) (b i),continuous_const,rfl,?_⟩
      intro t
      simp only [Loom.step]
      ring
    simpa only [slot,F,L,Loom.power,mul_zero,add_zero] using
      (Expansion.prod he).mul (Expansion.const (atWord n x b))
  have h₀ := Expansion.sum Finset.univ h
  have he (t : ℝ) :
      (∑ b, F b t * atWord n x b) = ∏ i, (x (a i)+t*applyTo P x (a i)+t^2*applyTo Q x (a i)) := by
    change applyTo (Loom.power n (Loom.step t P Q)) (atWord n x) a = _
    rw [← Loom.atWord_apply]
    have hi : Loom.step t P Q = Loom.eye + t • P + t^2 • Q := by
      funext i j
      simp only [Loom.step,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      ring
    rw [hi,← Loom.action_eq,map_add,map_add,map_smul,map_smul,_root_.add_apply,
      _root_.add_apply,_root_.smul_apply,_root_.smul_apply,Loom.action_eq,Loom.action_eq,
      Loom.action_eq,Loom.eye_apply]
    rfl
  have hk : (∑ b, Loom.power n eye a b * atWord n x b) = ∏ i, x (a i) := by
    change applyTo (Loom.power n eye) (atWord n x) a = _
    rw [Loom.power_eye,Loom.eye_apply]
    rfl
  simp only [he,hk] at h₀
  exact h₀.second (Expansion.prod (fun i =>
    Expansion.plain (x (a i)) (applyTo P x (a i)) (applyTo Q x (a i))))

#print axioms multiplier

end LatticeFlow
end
end Landau.Sharp
