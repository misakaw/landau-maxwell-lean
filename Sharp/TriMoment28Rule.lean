module
public import Sharp.TriMoment28Hom
@[expose] public section
namespace Landau.Sharp.TriMoment
noncomputable section
open Digits.Uni
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

open Set Filter Topology
variable {h q c : ℝ} {ι : Type}

namespace Rotation

variable {E : Type*} [TopologicalSpace E] {z : E} {B C : E → Coeff}

structure Smooth (B : E → Coeff) (z : E) : Prop where
  d₁ : ContinuousAt (fun v => (B v).d₁) z
  d₂ : ContinuousAt (fun v => (B v).d₂) z
  d₃ : ContinuousAt (fun v => (B v).d₃) z
  d₄ : ContinuousAt (fun v => (B v).d₄) z
  jump : ContinuousAt (fun v => (B v).jump) z
  turn₁ : ContinuousAt (fun v => (B v).turn₁) z
  turn₂ : ContinuousAt (fun v => (B v).turn₂) z
  turn₃ : ContinuousAt (fun v => (B v).turn₃) z
  source : ContinuousAt (fun v => (B v).source) z

theorem Smooth.column (hB : Smooth B z) (j : Bool) (a b c : E → ℝ) (i : ℕ)
    (ha : ContinuousAt a z) (hb : ContinuousAt b z) (hc : ContinuousAt c z) :
    ContinuousAt (fun v => (B v).column j (a v) (b v) (c v) i) z := by
  obtain ⟨h₁,h₂,_,_,_,ht,_,_,_⟩ := hB
  cases j <;> unfold Coeff.column <;> split <;> norm_num <;> fun_prop

theorem Smooth.matrix (hB : Smooth B z) (j : Bool) (k a b c d e : E → ℝ) (i : ℕ)
    (hk : ContinuousAt k z) (ha : ContinuousAt a z) (hb : ContinuousAt b z)
    (hc : ContinuousAt c z) (hd : ContinuousAt d z) (he : ContinuousAt e z) :
    ContinuousAt (fun v => (B v).matrix j (k v) (a v) (b v) (c v) (d v) (e v) i) z := by
  obtain ⟨_,h₂,h₃,h₄,hj,_,hs,ht,hf⟩ := hB
  cases j <;> unfold Coeff.matrix <;> split <;> norm_num <;> fun_prop

theorem update_continuous (hB : Smooth B z) (hC : Smooth C z) (m : Mode) (j : Bool)
    (k : E → ℝ) (w : E → State) (i : Coord)
    (hk : ContinuousAt k z) (hw : ∀ t, ContinuousAt (fun v => w v t) z) :
    ContinuousAt (fun v => update (B v) (C v) m j (k v) (w v) i) z := by
  have h₁ := hB.column j _ _ _ i.val (hw 0) (hw 1) (hw 2)
  have h₂ := hB.column j _ _ _ (i.val-3) (hw 3) (hw 4) (hw 5)
  have h₃ := hC.column j _ _ _ (i.val-3) (hw 0) (hw 1) (hw 2)
  have h₄ := hB.matrix j (fun _ => 0) _ _ _ _ _ i.val continuousAt_const
    (hw 0) (hw 1) (hw 2) (hw 3) (hw 4)
  have h₅ := hC.matrix j _ _ _ _ _ _ i.val hk (hw 6) (hw 7) (hw 8) (hw 9) (hw 10)
  have h₆ := hB.matrix j _ _ _ _ _ _ (i.val-6) hk (hw 6) (hw 7) (hw 8) (hw 9) (hw 10)
  unfold update
  split_ifs
  · exact h₁
  · exact h₂.add h₃
  · exact h₄.add h₅
  · exact continuousAt_const
  · exact h₆

theorem factor_pos (hh : h ≤ 1) : 0 < factor h :=
  mul_pos (by linarith) (by positivity)

theorem regular (m : Mode) (j : Bool) (v : ℝ × Param) (hv : v.1 ≤ 1) (i : Coord) :
    Regular (fun u : ℝ × Param => jet m j u.2.1 u.1 u.2.2.1 u.2.2.2 i) v := by
  have hn := (factor_pos hv).ne'
  have hF : ContinuousAt (fun u : ℝ × Param => factor u.1) v := by unfold factor;fun_prop
  have ha : Smooth (fun u : ℝ × Param => even u.2.1 u.1) v := by
    constructor <;> simp only [even,injection,rho] <;> fun_prop
  have hb : Smooth (fun u : ℝ × Param => dotEven u.2.1 u.1) v := by
    constructor <;> simp only [dotEven,injection,speed,rho] <;> fun_prop (disch := exact hn)
  have hc : Smooth (fun u : ℝ × Param => odd u.1) v := by
    constructor <;> simp only [odd,rho] <;> fun_prop
  have hd : Smooth (fun u : ℝ × Param => dotOdd u.2.1 u.1) v := by
    constructor <;> simp only [dotOdd,speed,rho] <;> fun_prop (disch := exact hn)
  have hk : ContinuousAt (fun u : ℝ × Param => u.2.2.1) v := by fun_prop
  have hw (t : Coord) : ContinuousAt (fun u : ℝ × Param => u.2.2.2 t) v := by fun_prop
  exact ⟨hw i,update_continuous ha hb m j _ _ i hk hw,update_continuous hc hd m j _ _ i hk hw⟩

def rule : Scheme where
  jet := jet
  base := fun _ _ _ _ _ _ _ => rfl
  homogeneous := homogeneous
  regular := regular
  drift_pair := drift_pair
  noise_eq := noise_eq

#print axioms rule

end Rotation

end
end Landau.Sharp.TriMoment
