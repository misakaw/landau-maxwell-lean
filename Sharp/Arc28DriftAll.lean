module
public import Sharp.Arc28Keys
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Arc

open Landau.Dynamics Landau.Velocity.Atom

variable {p q x y l u v z c : ℝ}

local macro "check_rotation_drift" : tactic => `(tactic|
  (norm_num [drift,indices,monomial,jets,Jet.mul,r₁,r₂,i₁,i₂,dr₁,dr₂,di₁,di₂,
    source,dsource,system,terms,row,features,mono] <;> ring))

theorem drift_k1 (q : ℝ) (w : State) :
    drift (indices .k1) q 0 1 w = system q (features w) .k1 := by check_rotation_drift

theorem drift_ka (q : ℝ) (w : State) :
    drift (indices .ka) q 0 1 w = system q (features w) .ka := by check_rotation_drift

theorem drift_kc (q : ℝ) (w : State) :
    drift (indices .kc) q 0 1 w = system q (features w) .kc := by check_rotation_drift

theorem drift_kh (q : ℝ) (w : State) :
    drift (indices .kh) q 0 1 w = system q (features w) .kh := by check_rotation_drift

theorem drift_km (q : ℝ) (w : State) :
    drift (indices .km) q 0 1 w = system q (features w) .km := by check_rotation_drift

theorem drift_kaa (q : ℝ) (w : State) :
    drift (indices .kaa) q 0 1 w = system q (features w) .kaa := by check_rotation_drift

theorem drift_kac (q : ℝ) (w : State) :
    drift (indices .kac) q 0 1 w = system q (features w) .kac := by check_rotation_drift

theorem drift_kah (q : ℝ) (w : State) :
    drift (indices .kah) q 0 1 w = system q (features w) .kah := by check_rotation_drift

theorem drift_kbb (q : ℝ) (w : State) :
    drift (indices .kbb) q 0 1 w = system q (features w) .kbb := by check_rotation_drift

theorem drift_kbd (q : ℝ) (w : State) :
    drift (indices .kbd) q 0 1 w = system q (features w) .kbd := by check_rotation_drift

theorem drift_kbk (q : ℝ) (w : State) :
    drift (indices .kbk) q 0 1 w = system q (features w) .kbk := by check_rotation_drift

theorem drift_kcc (q : ℝ) (w : State) :
    drift (indices .kcc) q 0 1 w = system q (features w) .kcc := by check_rotation_drift

theorem drift_kch (q : ℝ) (w : State) :
    drift (indices .kch) q 0 1 w = system q (features w) .kch := by check_rotation_drift

theorem drift_kcm (q : ℝ) (w : State) :
    drift (indices .kcm) q 0 1 w = system q (features w) .kcm := by check_rotation_drift

theorem drift_kdd (q : ℝ) (w : State) :
    drift (indices .kdd) q 0 1 w = system q (features w) .kdd := by check_rotation_drift

theorem drift_kdk (q : ℝ) (w : State) :
    drift (indices .kdk) q 0 1 w = system q (features w) .kdk := by check_rotation_drift

theorem drift_kdn (q : ℝ) (w : State) :
    drift (indices .kdn) q 0 1 w = system q (features w) .kdn := by check_rotation_drift

theorem drift_khh (q : ℝ) (w : State) :
    drift (indices .khh) q 0 1 w = system q (features w) .khh := by check_rotation_drift

theorem drift_kkk (q : ℝ) (w : State) :
    drift (indices .kkk) q 0 1 w = system q (features w) .kkk := by check_rotation_drift

theorem drift_kmm (q : ℝ) (w : State) :
    drift (indices .kmm) q 0 1 w = system q (features w) .kmm := by check_rotation_drift

theorem drift_knn (q : ℝ) (w : State) :
    drift (indices .knn) q 0 1 w = system q (features w) .knn := by check_rotation_drift

theorem drift_kaaa (q : ℝ) (w : State) :
    drift (indices .kaaa) q 0 1 w = system q (features w) .kaaa := by check_rotation_drift

theorem drift_kaac (q : ℝ) (w : State) :
    drift (indices .kaac) q 0 1 w = system q (features w) .kaac := by check_rotation_drift

theorem drift_kabb (q : ℝ) (w : State) :
    drift (indices .kabb) q 0 1 w = system q (features w) .kabb := by check_rotation_drift

theorem drift_kabd (q : ℝ) (w : State) :
    drift (indices .kabd) q 0 1 w = system q (features w) .kabd := by check_rotation_drift

theorem drift_kach (q : ℝ) (w : State) :
    drift (indices .kach) q 0 1 w = system q (features w) .kach := by check_rotation_drift

theorem drift_kadk (q : ℝ) (w : State) :
    drift (indices .kadk) q 0 1 w = system q (features w) .kadk := by check_rotation_drift

theorem drift_kbbc (q : ℝ) (w : State) :
    drift (indices .kbbc) q 0 1 w = system q (features w) .kbbc := by check_rotation_drift

theorem drift_kbck (q : ℝ) (w : State) :
    drift (indices .kbck) q 0 1 w = system q (features w) .kbck := by check_rotation_drift

theorem drift_kbdh (q : ℝ) (w : State) :
    drift (indices .kbdh) q 0 1 w = system q (features w) .kbdh := by check_rotation_drift

theorem drift_kccc (q : ℝ) (w : State) :
    drift (indices .kccc) q 0 1 w = system q (features w) .kccc := by check_rotation_drift

theorem drift_kccm (q : ℝ) (w : State) :
    drift (indices .kccm) q 0 1 w = system q (features w) .kccm := by check_rotation_drift

theorem drift_kcdd (q : ℝ) (w : State) :
    drift (indices .kcdd) q 0 1 w = system q (features w) .kcdd := by check_rotation_drift

theorem drift_kcdn (q : ℝ) (w : State) :
    drift (indices .kcdn) q 0 1 w = system q (features w) .kcdn := by check_rotation_drift

theorem drift_kchh (q : ℝ) (w : State) :
    drift (indices .kchh) q 0 1 w = system q (features w) .kchh := by check_rotation_drift

theorem drift_kckk (q : ℝ) (w : State) :
    drift (indices .kckk) q 0 1 w = system q (features w) .kckk := by check_rotation_drift

theorem drift_kcmm (q : ℝ) (w : State) :
    drift (indices .kcmm) q 0 1 w = system q (features w) .kcmm := by check_rotation_drift

theorem drift_kcnn (q : ℝ) (w : State) :
    drift (indices .kcnn) q 0 1 w = system q (features w) .kcnn := by check_rotation_drift

theorem drift_kddm (q : ℝ) (w : State) :
    drift (indices .kddm) q 0 1 w = system q (features w) .kddm := by check_rotation_drift

theorem drift_kdhk (q : ℝ) (w : State) :
    drift (indices .kdhk) q 0 1 w = system q (features w) .kdhk := by check_rotation_drift

theorem drift_kdmn (q : ℝ) (w : State) :
    drift (indices .kdmn) q 0 1 w = system q (features w) .kdmn := by check_rotation_drift

theorem drift_kaaaa (q : ℝ) (w : State) :
    drift (indices .kaaaa) q 0 1 w = system q (features w) .kaaaa := by check_rotation_drift

theorem drift_kaabb (q : ℝ) (w : State) :
    drift (indices .kaabb) q 0 1 w = system q (features w) .kaabb := by check_rotation_drift

theorem drift_kbbbb (q : ℝ) (w : State) :
    drift (indices .kbbbb) q 0 1 w = system q (features w) .kbbbb := by check_rotation_drift

theorem drift_kcccc (q : ℝ) (w : State) :
    drift (indices .kcccc) q 0 1 w = system q (features w) .kcccc := by check_rotation_drift

theorem drift_kcccm (q : ℝ) (w : State) :
    drift (indices .kcccm) q 0 1 w = system q (features w) .kcccm := by check_rotation_drift

theorem drift_kccdd (q : ℝ) (w : State) :
    drift (indices .kccdd) q 0 1 w = system q (features w) .kccdd := by check_rotation_drift

theorem drift_kccdn (q : ℝ) (w : State) :
    drift (indices .kccdn) q 0 1 w = system q (features w) .kccdn := by check_rotation_drift

theorem drift_kccmm (q : ℝ) (w : State) :
    drift (indices .kccmm) q 0 1 w = system q (features w) .kccmm := by check_rotation_drift

theorem drift_kccnn (q : ℝ) (w : State) :
    drift (indices .kccnn) q 0 1 w = system q (features w) .kccnn := by check_rotation_drift

theorem drift_kcddm (q : ℝ) (w : State) :
    drift (indices .kcddm) q 0 1 w = system q (features w) .kcddm := by check_rotation_drift

theorem drift_kcdmn (q : ℝ) (w : State) :
    drift (indices .kcdmn) q 0 1 w = system q (features w) .kcdmn := by check_rotation_drift

theorem drift_kdddd (q : ℝ) (w : State) :
    drift (indices .kdddd) q 0 1 w = system q (features w) .kdddd := by check_rotation_drift

theorem drift_kdddn (q : ℝ) (w : State) :
    drift (indices .kdddn) q 0 1 w = system q (features w) .kdddn := by check_rotation_drift

theorem drift_kddmm (q : ℝ) (w : State) :
    drift (indices .kddmm) q 0 1 w = system q (features w) .kddmm := by check_rotation_drift

theorem drift_kddnn (q : ℝ) (w : State) :
    drift (indices .kddnn) q 0 1 w = system q (features w) .kddnn := by check_rotation_drift

/-- The actual step yields the closed system by evaluation of the drift at 0. -/
theorem correct (q : ℝ) (w : State) : ∀ i : Key,
    drift (indices i) q 0 1 w = system q (features w) i
  | .k1 => drift_k1 q w
  | .ka => drift_ka q w
  | .kc => drift_kc q w
  | .kh => drift_kh q w
  | .km => drift_km q w
  | .kaa => drift_kaa q w
  | .kac => drift_kac q w
  | .kah => drift_kah q w
  | .kbb => drift_kbb q w
  | .kbd => drift_kbd q w
  | .kbk => drift_kbk q w
  | .kcc => drift_kcc q w
  | .kch => drift_kch q w
  | .kcm => drift_kcm q w
  | .kdd => drift_kdd q w
  | .kdk => drift_kdk q w
  | .kdn => drift_kdn q w
  | .khh => drift_khh q w
  | .kkk => drift_kkk q w
  | .kmm => drift_kmm q w
  | .knn => drift_knn q w
  | .kaaa => drift_kaaa q w
  | .kaac => drift_kaac q w
  | .kabb => drift_kabb q w
  | .kabd => drift_kabd q w
  | .kach => drift_kach q w
  | .kadk => drift_kadk q w
  | .kbbc => drift_kbbc q w
  | .kbck => drift_kbck q w
  | .kbdh => drift_kbdh q w
  | .kccc => drift_kccc q w
  | .kccm => drift_kccm q w
  | .kcdd => drift_kcdd q w
  | .kcdn => drift_kcdn q w
  | .kchh => drift_kchh q w
  | .kckk => drift_kckk q w
  | .kcmm => drift_kcmm q w
  | .kcnn => drift_kcnn q w
  | .kddm => drift_kddm q w
  | .kdhk => drift_kdhk q w
  | .kdmn => drift_kdmn q w
  | .kaaaa => drift_kaaaa q w
  | .kaabb => drift_kaabb q w
  | .kbbbb => drift_kbbbb q w
  | .kcccc => drift_kcccc q w
  | .kcccm => drift_kcccm q w
  | .kccdd => drift_kccdd q w
  | .kccdn => drift_kccdn q w
  | .kccmm => drift_kccmm q w
  | .kccnn => drift_kccnn q w
  | .kcddm => drift_kcddm q w
  | .kcdmn => drift_kcdmn q w
  | .kdddd => drift_kdddd q w
  | .kdddn => drift_kdddn q w
  | .kddmm => drift_kddmm q w
  | .kddnn => drift_kddnn q w

#print axioms correct

end Arc

end
end Landau.Sharp
