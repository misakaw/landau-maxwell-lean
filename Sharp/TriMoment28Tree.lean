module
public import Sharp.TriMoment28Mesh
@[expose] public section
namespace Landau.Sharp.TriMoment
noncomputable section
open Digits.Uni
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

open Set Filter Topology
variable {h q c : ℝ} {ι : Type}

open Arc (clock lost)

abbrev Choice := Bool × Bool
abbrev Pattern (N : ℕ) := Fin N → Choice

def splitPattern (N : ℕ) : Pattern (N+1) ≃ Choice × Pattern N where
  toFun σ := (σ 0, fun i => σ i.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv σ := by
    funext i
    cases i using Fin.cases <;> rfl
  right_inv p := by
    rcases p with ⟨a,σ⟩
    simp

def uniform {N : ℕ} (f : Pattern N → ℝ) :=
  (Fintype.card (Pattern N) : ℝ)⁻¹ * ∑ σ, f σ

variable {N : ℕ}

theorem uniform_succ (f : Pattern (N+1) → ℝ) :
    uniform f = uniform (fun σ : Pattern N =>
      ((f (Fin.cons (true,true) σ)+f (Fin.cons (true,false) σ))/2+
       (f (Fin.cons (false,true) σ)+f (Fin.cons (false,false) σ))/2)/2) := by
  classical
  let e := splitPattern N
  have hsum : (∑ σ : Pattern (N+1), f σ) =
      ∑ p : Choice × Pattern N, f (Fin.cons p.1 p.2) :=
    Fintype.sum_equiv e f (fun p => f (Fin.cons p.1 p.2)) (fun σ => congrArg f (e.left_inv σ).symm)
  have hcard : Fintype.card (Pattern (N+1)) = 4*Fintype.card (Pattern N) := by
    rw [Fintype.card_congr e,Fintype.card_prod]
    simp [Choice]
  unfold uniform
  rw [hsum,hcard]
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,← Finset.sum_div,Finset.sum_add_distrib,
    Nat.cast_mul,Nat.cast_ofNat,mul_inv_rev]
  ring

def track (J : Scheme) (m : Mode) (w : State) (q : ℝ) (N : ℕ) :
    (i : ℕ) → Pattern i → State
  | 0, _ => w
  | i+1, σ => J.step m (σ 0).1 (clock q N i) (lost q N i)
      (if (σ 0).2 then sine (lost q N i) else -sine (lost q N i))
      (track J m w q N i (fun j => σ j.succ))

variable (J : Scheme) (M : Model ι)

def terminal (q : ℝ) (N : ℕ) := track J M.mode (initial M.seed) q N N

theorem track_eval (q : ℝ) (N : ℕ) (i : ℕ) (f : State → ℝ) :
    process J M q N i f =
      uniform (fun σ => f (track J M.mode (initial M.seed) q N i σ)) := by
  induction i generalizing f with
  | zero =>
    change f (initial M.seed) = _
    simp [uniform,track]
  | succ i ih =>
    let Q := clock q N i
    let h := lost q N i
    let g := fun w => J.branches M.mode Q h (sine h) w f
    change process J M q N i g = _
    rw [ih,uniform_succ]
    apply congrArg uniform
    funext σ
    simp only [g,Scheme.branches,Scheme.average,track,Fin.cons_zero,Fin.cons_succ,Q,h]
    rfl

theorem moment_identity (q : ℝ) (N : ℕ) (i : ι) :
    (atEnd J M q N).moments M i =
      uniform (fun σ => features M.indices (lift (terminal J M q N σ)) i) :=
  track_eval J M q N N _

theorem moment_convergence [Fintype ι] [Nonempty ι] {R : ℕ → ℝ}
    {N : ℕ → ℕ} (hn : Tendsto N atTop atTop)
    (hr : ∀ᶠ n in atTop, R n ∈ Icc (1/2:ℝ) 1) (hq : Tendsto R atTop (𝓝 q)) (i : ι) :
    Tendsto (fun n => uniform (fun σ =>
      features M.indices (lift (terminal J M (R n) (N n) σ)) i)) atTop (𝓝 (M.table.sol q i)) := by
  simpa only [moment_identity] using tendsto_pi_nhds.mp (convergence_end J M hn hr hq) i

#print axioms moment_convergence

end
end Landau.Sharp.TriMoment
