module
public import Sharp.TriMoment28Permute
public import Sharp.TriMoment28Duo
public import Sharp.TriMoment28Ready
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

open scoped Matrix
variable {b : Bool} {N : ℕ} {i j : ℕ} {a : ℝ}

def rayRate (q : ℝ) (N i : ℕ) : VectorField N :=
  fun σ => sideRate q (col q N σ i) (dcol q N σ i)

def rayMean (q : ℝ) (N i : ℕ) : VectorField N :=
  fun σ => sideMean (Estimates.width q) (col q N σ i)

def rayDirect (q : ℝ) (N i : ℕ) : VectorField N :=
  fun σ => sideRate q (col q N σ i) (dcol q N σ i) +
    (1/2:ℝ) • sideMean (Estimates.width q) (col q N σ i)

theorem Exchange.dcol_eq (he : Exchange b i j a) (h : Ready q N)
    (hi : i < 3) (hj : j < 3) (σ : Pattern N) :
    mirror b *ᵥ dcol q N σ i = a • dcol q N (reword b σ) j :=
  transfer_col h.clock h.pos hi hj a _ _ _ (he.col_eq σ)

theorem Exchange.rate (he : Exchange b i j a) (h : Ready q N) (hi : i < 3) (hj : j < 3) :
    Carries b a (rayRate q N i) (rayRate q N j) := by
  intro σ
  rw [rayRate,mirror_side,he.col_eq,he.dcol_eq h hi hj,side_scale]
  rfl

theorem Exchange.mean (he : Exchange b i j a) (q : ℝ) (N : ℕ) :
    Carries b a (rayMean q N i) (rayMean q N j) := by
  intro σ
  rw [rayMean,(mirror_mean b _ a _).1,he.col_eq,(mirror_mean b _ a _).2]
  rfl

theorem Exchange.direct (he : Exchange b i j a) (h : Ready q N) (hi : i < 3) (hj : j < 3) :
    Carries b a (rayDirect q N i) (rayDirect q N j) := by
  intro σ
  change mirror b *ᵥ (rayRate q N i σ + (1/2:ℝ) • rayMean q N i σ) =
    a • (rayRate q N j (reword b σ) + (1/2:ℝ) • rayMean q N j (reword b σ))
  rw [Matrix.mulVec_add,Matrix.mulVec_smul,he.rate h hi hj,he.mean,smul_add,smul_comm _ a]

theorem metric_respects (q : ℝ) (N : ℕ) : Respects (metric q N) :=
  fun b σ => Across.metric b q N σ

theorem Ready.fixed (h : Ready q N) (b : Bool) :
    Carries b 1 (rate0 q N) (rate0 q N) := by
  intro σ
  rw [rate0,mirror_hot,(exchange0 b).col_eq,(exchange0 b).dcol_eq h (by decide) (by decide),
    one_smul,one_smul,one_smul]
  rfl

theorem Ready.rates (h : Ready q N) : Duo (rayRate q N 1) (rayRate q N 2) :=
  ⟨reflect1.rate h (by decide) (by decide),reflect2.rate h (by decide) (by decide),
    swap12.rate h (by decide) (by decide)⟩

theorem means (q : ℝ) (N : ℕ) : Duo (rayMean q N 1) (rayMean q N 2) :=
  ⟨reflect1.mean q N,reflect2.mean q N,swap12.mean q N⟩

theorem Ready.directions (h : Ready q N) : Duo (rayDirect q N 1) (rayDirect q N 2) :=
  ⟨reflect1.direct h (by decide) (by decide),reflect2.direct h (by decide) (by decide),
    swap12.direct h (by decide) (by decide)⟩

end Rotation

#print axioms Rotation.Ready.fixed
#print axioms Rotation.Ready.directions

end
end Landau.Sharp.TriMoment
