module
public import Sharp.TriMoment28QDerivative
public import Sharp.TriMoment28Extension
public import Sharp.TriMoment28Smooth
public import Sharp.TriMoment28Deck
public import Sharp.TriSpeed28Det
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
variable {N : ℕ} {s l δ η z : ℝ}

def commonCov (q l : ℝ) (N : ℕ) (i : Draw N) := Q1 q l N (plane N i)
def commonSlope (q l : ℝ) (N : ℕ) (i : Draw N) := P1 q l N (plane N i)

def mixedCov (q δ η : ℝ) (N : ℕ) (z : ℝ) (i : Draw N) :=
  Q3 q δ η z N (plane N i) (coin N i)
def mixedSlope (q η : ℝ) (N : ℕ) (i : Draw N) :=
  P3 q η N (plane N i) (coin N i)

theorem common_deriv (hs : s ∈ Ioc (0:ℝ) (77/1521)) (hn : 0 < N) (l : ℝ) (i : Draw N) :
    TriGauss.HasMatDerivAt (fun u => commonCov (root u) l N i)
      (boostMat chartDrift (commonCov (root s) l N i) (commonSlope (root s) l N i)) s :=
  speed_Q1 hs hn (plane N i) l

theorem common_cont (hs : s ∈ Ioc (0:ℝ) (77/1521)) (hn : 0 < N)
    (l : ℝ) (i : Draw N) (j k : Fin 3) :
    ContinuousAt (fun u => commonSlope (root u) l N i j k) s := by
  simp only [commonSlope,P1,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  exact ((continuousAt_const.sub (width_cont.continuousAt.mul continuousAt_const)).mul
    (gamma_cont hs hn (plane N i) j k)).add
    (continuousAt_const.mul (gap_cont hs hn (plane N i) j k))

theorem common_cont_raw (hs : s ∈ Ioc (0:ℝ) (77/1521)) (hn : 0 < N)
    (l : ℝ) (i : Draw N) (j k : Fin 3) :
    ContinuousAt (fun u =>
      boostMat chartDrift (commonCov (root u) l N i) (commonSlope (root u) l N i) j k) s :=
  (common_cont hs hn l i j k).add (continuousAt_const.mul
    (common_deriv hs hn l i j k).continuousAt)

theorem common_symmetric (q l : ℝ) (N : ℕ) (i : Draw N) :
    (commonSlope q l N i).IsSymm :=
  (P1_isHermitian q l N (plane N i)).isSymm

theorem common_spd (hs : s ∈ Ioc (0:ℝ) (77/1521)) (hn : 0 < N)
    (hl : l ∈ Icc (0:ℝ) (1/4)) (i : Draw N) :
    (commonCov (root s) l N i).PosDef := by
  refine Q1_pos _ (grid_root hs).band _ hn _ l hl.1 ?_
  rw [width_id hs]
  linarith only [mul_le_mul hs.2 hl.2 hl.1 (by norm_num)]

theorem mixed_symmetric (q η : ℝ) (N : ℕ) (i : Draw N) :
    (mixedSlope q η N i).IsSymm :=
  (P3_isHermitian η q N (plane N i) (coin N i)).isSymm

theorem mixed_near (hq : q ∈ Ico (1/2:ℝ) 1) (hn : 0 < N)
    (hd : δ ∈ Icc (0:ℝ) (1/200)) (hη : |η| ≤ δ/2) (hz : z ∈ Icc (0:ℝ) 1) :
    ∀ᶠ u in 𝓝 z, ∀ i, (mixedCov q δ η N u i).PosDef :=
  (cov_extension hq hn hd hη hz).mono fun _ hu i => hu (plane N i) (coin N i)

theorem mixed_deriv (hq : q ∈ Ico (1/2:ℝ) 1) (δ η z : ℝ) (i : Draw N) :
    TriGauss.HasMatDerivAt (fun u => mixedCov q δ η N u i) (mixedSlope q η N i) z := by
  have hh := speed_Q3 hq (δ/Estimates.width q) η z (plane N i) (coin N i)
  rw [mul_div_cancel₀ _ (width_pos hq).ne'] at hh
  exact hh

theorem mixed_zero (hq : q ∈ Ico (1/2:ℝ) 1) (l η : ℝ) (N : ℕ) :
    mixedCov q (Estimates.width q*l) η N 0 = commonCov q l N := by
  funext i
  rw [mixedCov,Q3_eq hq,zero_smul,add_zero]
  rfl

theorem mixed_flat (hq : q ∈ Ico (1/2:ℝ) 1) (l z : ℝ) (N : ℕ) :
    mixedCov q (Estimates.width q*l) 0 N z = commonCov q l N := by
  funext i
  rw [mixedCov,Q3_eq hq,P3,offAxis_zero,rescale,Matrix.mul_zero,Matrix.zero_mul,
    smul_zero,add_zero]
  rfl

end Rotation

#print axioms Rotation.common_cont_raw
#print axioms Rotation.common_spd
#print axioms Rotation.mixed_near
#print axioms Rotation.mixed_flat

end
end Landau.Sharp.TriMoment
