module
public import Sharp.Arc28Solution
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

set_option maxHeartbeats 13000000
set_option maxRecDepth 8000
local macro "check_rotation_moment" : tactic => `(tactic|
  (norm_num [slope,speed,powers,denominator,system,terms,row,solution,value] <;> ring))

theorem ode_k1 (q : ℝ) :
    slope q .k1 = system q (solution q) .k1 := by check_rotation_moment

theorem ode_ka (q : ℝ) :
    slope q .ka = system q (solution q) .ka := by check_rotation_moment

theorem ode_kc (q : ℝ) :
    slope q .kc = system q (solution q) .kc := by check_rotation_moment

theorem ode_kh (q : ℝ) :
    slope q .kh = system q (solution q) .kh := by check_rotation_moment

theorem ode_km (q : ℝ) :
    slope q .km = system q (solution q) .km := by check_rotation_moment

theorem ode_kaa (q : ℝ) :
    slope q .kaa = system q (solution q) .kaa := by check_rotation_moment

theorem ode_kac (q : ℝ) :
    slope q .kac = system q (solution q) .kac := by check_rotation_moment

theorem ode_kah (q : ℝ) :
    slope q .kah = system q (solution q) .kah := by check_rotation_moment

theorem ode_kbb (q : ℝ) :
    slope q .kbb = system q (solution q) .kbb := by check_rotation_moment

theorem ode_kbd (q : ℝ) :
    slope q .kbd = system q (solution q) .kbd := by check_rotation_moment

theorem ode_kbk (q : ℝ) :
    slope q .kbk = system q (solution q) .kbk := by check_rotation_moment

theorem ode_kcc (q : ℝ) :
    slope q .kcc = system q (solution q) .kcc := by check_rotation_moment

theorem ode_kch (q : ℝ) :
    slope q .kch = system q (solution q) .kch := by check_rotation_moment

theorem ode_kcm (q : ℝ) :
    slope q .kcm = system q (solution q) .kcm := by check_rotation_moment

theorem ode_kdd (q : ℝ) :
    slope q .kdd = system q (solution q) .kdd := by check_rotation_moment

theorem ode_kdk (q : ℝ) :
    slope q .kdk = system q (solution q) .kdk := by check_rotation_moment

theorem ode_kdn (q : ℝ) :
    slope q .kdn = system q (solution q) .kdn := by check_rotation_moment

theorem ode_khh (q : ℝ) :
    slope q .khh = system q (solution q) .khh := by check_rotation_moment

theorem ode_kkk (q : ℝ) :
    slope q .kkk = system q (solution q) .kkk := by check_rotation_moment

theorem ode_kmm (q : ℝ) :
    slope q .kmm = system q (solution q) .kmm := by check_rotation_moment

theorem ode_knn (q : ℝ) :
    slope q .knn = system q (solution q) .knn := by check_rotation_moment

theorem ode_kaaa (q : ℝ) :
    slope q .kaaa = system q (solution q) .kaaa := by check_rotation_moment

theorem ode_kaac (q : ℝ) :
    slope q .kaac = system q (solution q) .kaac := by check_rotation_moment

theorem ode_kabb (q : ℝ) :
    slope q .kabb = system q (solution q) .kabb := by check_rotation_moment

theorem ode_kabd (q : ℝ) :
    slope q .kabd = system q (solution q) .kabd := by check_rotation_moment

theorem ode_kach (q : ℝ) :
    slope q .kach = system q (solution q) .kach := by check_rotation_moment

theorem ode_kadk (q : ℝ) :
    slope q .kadk = system q (solution q) .kadk := by check_rotation_moment

theorem ode_kbbc (q : ℝ) :
    slope q .kbbc = system q (solution q) .kbbc := by check_rotation_moment

theorem ode_kbck (q : ℝ) :
    slope q .kbck = system q (solution q) .kbck := by check_rotation_moment

theorem ode_kbdh (q : ℝ) :
    slope q .kbdh = system q (solution q) .kbdh := by check_rotation_moment

theorem ode_kccc (q : ℝ) :
    slope q .kccc = system q (solution q) .kccc := by check_rotation_moment

theorem ode_kccm (q : ℝ) :
    slope q .kccm = system q (solution q) .kccm := by check_rotation_moment

theorem ode_kcdd (q : ℝ) :
    slope q .kcdd = system q (solution q) .kcdd := by check_rotation_moment

theorem ode_kcdn (q : ℝ) :
    slope q .kcdn = system q (solution q) .kcdn := by check_rotation_moment

theorem ode_kchh (q : ℝ) :
    slope q .kchh = system q (solution q) .kchh := by check_rotation_moment

theorem ode_kckk (q : ℝ) :
    slope q .kckk = system q (solution q) .kckk := by check_rotation_moment

theorem ode_kcmm (q : ℝ) :
    slope q .kcmm = system q (solution q) .kcmm := by check_rotation_moment

theorem ode_kcnn (q : ℝ) :
    slope q .kcnn = system q (solution q) .kcnn := by check_rotation_moment

theorem ode_kddm (q : ℝ) :
    slope q .kddm = system q (solution q) .kddm := by check_rotation_moment

theorem ode_kdhk (q : ℝ) :
    slope q .kdhk = system q (solution q) .kdhk := by check_rotation_moment

theorem ode_kdmn (q : ℝ) :
    slope q .kdmn = system q (solution q) .kdmn := by check_rotation_moment

theorem ode_kaaaa (q : ℝ) :
    slope q .kaaaa = system q (solution q) .kaaaa := by check_rotation_moment

theorem ode_kaabb (q : ℝ) :
    slope q .kaabb = system q (solution q) .kaabb := by check_rotation_moment

theorem ode_kbbbb (q : ℝ) :
    slope q .kbbbb = system q (solution q) .kbbbb := by check_rotation_moment

theorem ode_kcccc (q : ℝ) :
    slope q .kcccc = system q (solution q) .kcccc := by check_rotation_moment

theorem ode_kcccm (q : ℝ) :
    slope q .kcccm = system q (solution q) .kcccm := by check_rotation_moment

theorem ode_kccdd (q : ℝ) :
    slope q .kccdd = system q (solution q) .kccdd := by check_rotation_moment

theorem ode_kccdn (q : ℝ) :
    slope q .kccdn = system q (solution q) .kccdn := by check_rotation_moment

theorem ode_kccmm (q : ℝ) :
    slope q .kccmm = system q (solution q) .kccmm := by check_rotation_moment

theorem ode_kccnn (q : ℝ) :
    slope q .kccnn = system q (solution q) .kccnn := by check_rotation_moment

theorem ode_kcddm (q : ℝ) :
    slope q .kcddm = system q (solution q) .kcddm := by check_rotation_moment

theorem ode_kcdmn (q : ℝ) :
    slope q .kcdmn = system q (solution q) .kcdmn := by check_rotation_moment

theorem ode_kdddd (q : ℝ) :
    slope q .kdddd = system q (solution q) .kdddd := by check_rotation_moment

theorem ode_kdddn (q : ℝ) :
    slope q .kdddn = system q (solution q) .kdddn := by check_rotation_moment

theorem ode_kddmm (q : ℝ) :
    slope q .kddmm = system q (solution q) .kddmm := by check_rotation_moment

theorem ode_kddnn (q : ℝ) :
    slope q .kddnn = system q (solution q) .kddnn := by check_rotation_moment

/-- All moment equations in the polynomial parameter q. -/
theorem equations (q : ℝ) : ∀ i : Key,
    slope q i = system q (solution q) i
  | .k1 => ode_k1 q
  | .ka => ode_ka q
  | .kc => ode_kc q
  | .kh => ode_kh q
  | .km => ode_km q
  | .kaa => ode_kaa q
  | .kac => ode_kac q
  | .kah => ode_kah q
  | .kbb => ode_kbb q
  | .kbd => ode_kbd q
  | .kbk => ode_kbk q
  | .kcc => ode_kcc q
  | .kch => ode_kch q
  | .kcm => ode_kcm q
  | .kdd => ode_kdd q
  | .kdk => ode_kdk q
  | .kdn => ode_kdn q
  | .khh => ode_khh q
  | .kkk => ode_kkk q
  | .kmm => ode_kmm q
  | .knn => ode_knn q
  | .kaaa => ode_kaaa q
  | .kaac => ode_kaac q
  | .kabb => ode_kabb q
  | .kabd => ode_kabd q
  | .kach => ode_kach q
  | .kadk => ode_kadk q
  | .kbbc => ode_kbbc q
  | .kbck => ode_kbck q
  | .kbdh => ode_kbdh q
  | .kccc => ode_kccc q
  | .kccm => ode_kccm q
  | .kcdd => ode_kcdd q
  | .kcdn => ode_kcdn q
  | .kchh => ode_kchh q
  | .kckk => ode_kckk q
  | .kcmm => ode_kcmm q
  | .kcnn => ode_kcnn q
  | .kddm => ode_kddm q
  | .kdhk => ode_kdhk q
  | .kdmn => ode_kdmn q
  | .kaaaa => ode_kaaaa q
  | .kaabb => ode_kaabb q
  | .kbbbb => ode_kbbbb q
  | .kcccc => ode_kcccc q
  | .kcccm => ode_kcccm q
  | .kccdd => ode_kccdd q
  | .kccdn => ode_kccdn q
  | .kccmm => ode_kccmm q
  | .kccnn => ode_kccnn q
  | .kcddm => ode_kcddm q
  | .kcdmn => ode_kcdmn q
  | .kdddd => ode_kdddd q
  | .kdddn => ode_kdddn q
  | .kddmm => ode_kddmm q
  | .kddnn => ode_kddnn q

#print axioms equations

end Arc

end
end Landau.Sharp
