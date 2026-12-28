module
public import Sharp.Arc28Step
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

/-- A list of monomials closed under the angular moment equation.
The letters a,b,c,d stand for zr,zi,lr,li, and h,k,m,n for their
clock derivatives. k1 is the constant. -/
inductive Key
  | k1 | ka | kc | kh | km | kaa | kac
  | kah | kbb | kbd | kbk | kcc | kch | kcm
  | kdd | kdk | kdn | khh | kkk | kmm | knn
  | kaaa | kaac | kabb | kabd | kach | kadk | kbbc
  | kbck | kbdh | kccc | kccm | kcdd | kcdn | kchh
  | kckk | kcmm | kcnn | kddm | kdhk | kdmn | kaaaa
  | kaabb | kbbbb | kcccc | kcccm | kccdd | kccdn | kccmm
  | kccnn | kcddm | kcdmn | kdddd | kdddn | kddmm | kddnn
  deriving DecidableEq, Fintype

abbrev Vector := Key → ℝ

def indices : Key → List Coord
  | .k1 => []
  | .ka => [.zr]
  | .kc => [.lr]
  | .kh => [.dzr]
  | .km => [.dlr]
  | .kaa => [.zr,.zr]
  | .kac => [.zr,.lr]
  | .kah => [.zr,.dzr]
  | .kbb => [.zi,.zi]
  | .kbd => [.zi,.li]
  | .kbk => [.zi,.dzi]
  | .kcc => [.lr,.lr]
  | .kch => [.lr,.dzr]
  | .kcm => [.lr,.dlr]
  | .kdd => [.li,.li]
  | .kdk => [.li,.dzi]
  | .kdn => [.li,.dli]
  | .khh => [.dzr,.dzr]
  | .kkk => [.dzi,.dzi]
  | .kmm => [.dlr,.dlr]
  | .knn => [.dli,.dli]
  | .kaaa => [.zr,.zr,.zr]
  | .kaac => [.zr,.zr,.lr]
  | .kabb => [.zr,.zi,.zi]
  | .kabd => [.zr,.zi,.li]
  | .kach => [.zr,.lr,.dzr]
  | .kadk => [.zr,.li,.dzi]
  | .kbbc => [.zi,.zi,.lr]
  | .kbck => [.zi,.lr,.dzi]
  | .kbdh => [.zi,.li,.dzr]
  | .kccc => [.lr,.lr,.lr]
  | .kccm => [.lr,.lr,.dlr]
  | .kcdd => [.lr,.li,.li]
  | .kcdn => [.lr,.li,.dli]
  | .kchh => [.lr,.dzr,.dzr]
  | .kckk => [.lr,.dzi,.dzi]
  | .kcmm => [.lr,.dlr,.dlr]
  | .kcnn => [.lr,.dli,.dli]
  | .kddm => [.li,.li,.dlr]
  | .kdhk => [.li,.dzr,.dzi]
  | .kdmn => [.li,.dlr,.dli]
  | .kaaaa => [.zr,.zr,.zr,.zr]
  | .kaabb => [.zr,.zr,.zi,.zi]
  | .kbbbb => [.zi,.zi,.zi,.zi]
  | .kcccc => [.lr,.lr,.lr,.lr]
  | .kcccm => [.lr,.lr,.lr,.dlr]
  | .kccdd => [.lr,.lr,.li,.li]
  | .kccdn => [.lr,.lr,.li,.dli]
  | .kccmm => [.lr,.lr,.dlr,.dlr]
  | .kccnn => [.lr,.lr,.dli,.dli]
  | .kcddm => [.lr,.li,.li,.dlr]
  | .kcdmn => [.lr,.li,.dlr,.dli]
  | .kdddd => [.li,.li,.li,.li]
  | .kdddn => [.li,.li,.li,.dli]
  | .kddmm => [.li,.li,.dlr,.dlr]
  | .kddnn => [.li,.li,.dli,.dli]

def features (w : State) (i : Key) := mono w (indices i)

theorem degree (i : Key) : (indices i).length ≤ 4 := by
  cases i <;> decide

abbrev Term := ℤ × ℕ × Key

/-- Each term (a,j,k) means (a/2) q^j times the k-th moment. -/
def terms : Key → List Term
  | .k1 => []
  | .ka => [(-4,0,.ka)]
  | .kc => [(4,8,.k1),(-12,0,.kc)]
  | .kh => [(-4,1,.ka),(-4,0,.kh)]
  | .km => [(-32,8,.k1),(36,9,.k1),(-12,1,.kc),(-12,0,.km)]
  | .kaa => [(-8,0,.kaa),(4,0,.kbb)]
  | .kac => [(4,8,.ka),(-16,0,.kac),(8,0,.kbd)]
  | .kah => [(-4,1,.kaa),(-8,0,.kah),(2,1,.kbb),(4,0,.kbk)]
  | .kbb => [(4,0,.kaa),(-8,0,.kbb)]
  | .kbd => [(8,0,.kac),(-16,0,.kbd)]
  | .kbk => [(2,1,.kaa),(4,0,.kah),(-4,1,.kbb),(-8,0,.kbk)]
  | .kcc => [(8,8,.kc),(-24,0,.kcc),(16,0,.kdd)]
  | .kch => [(-4,1,.kac),(4,1,.kbd),(-16,0,.kch),(8,0,.kdk),(4,8,.kh)]
  | .kcm => [(-32,8,.kc),(36,9,.kc),(-12,1,.kcc),(-24,0,.kcm),(8,1,.kdd),(16,0,.kdn),(4,8,.km)]
  | .kdd => [(16,0,.kcc),(-24,0,.kdd)]
  | .kdk => [(4,1,.kac),(-4,1,.kbd),(8,0,.kch),(-16,0,.kdk)]
  | .kdn => [(8,1,.kcc),(16,0,.kcm),(-12,1,.kdd),(-24,0,.kdn)]
  | .khh => [(-8,1,.kah),(1,2,.kbb),(4,1,.kbk),(-8,0,.khh),(4,0,.kkk)]
  | .kkk => [(1,2,.kaa),(4,1,.kah),(-8,1,.kbk),(4,0,.khh),(-8,0,.kkk)]
  | .kmm => [(-24,1,.kcm),(4,2,.kdd),(16,1,.kdn),(-64,8,.km),(72,9,.km),(-24,0,.kmm),(16,0,.knn)]
  | .knn => [(4,2,.kcc),(16,1,.kcm),(-24,1,.kdn),(16,0,.kmm),(-24,0,.knn)]
  | .kaaa => [(-12,0,.kaaa),(12,0,.kabb)]
  | .kaac => [(4,8,.kaa),(-20,0,.kaac),(16,0,.kabd),(4,0,.kbbc)]
  | .kabb => [(4,0,.kaaa),(-20,0,.kabb)]
  | .kabd => [(8,0,.kaac),(-24,0,.kabd),(-8,0,.kbbc)]
  | .kach => [(-4,1,.kaac),(4,1,.kabd),(-20,0,.kach),(8,0,.kadk),(4,8,.kah),(2,1,.kbbc),(4,0,.kbck),(8,0,.kbdh)]
  | .kadk => [(4,1,.kaac),(-6,1,.kabd),(8,0,.kach),(-20,0,.kadk),(-8,0,.kbck),(-4,0,.kbdh)]
  | .kbbc => [(4,0,.kaac),(-16,0,.kabd),(4,8,.kbb),(-20,0,.kbbc)]
  | .kbck => [(2,1,.kaac),(-4,1,.kabd),(4,0,.kach),(-8,0,.kadk),(-4,1,.kbbc),(-20,0,.kbck),(-8,0,.kbdh),(4,8,.kbk)]
  | .kbdh => [(-6,1,.kabd),(8,0,.kach),(-4,0,.kadk),(-4,1,.kbbc),(-8,0,.kbck),(-20,0,.kbdh)]
  | .kccc => [(12,8,.kcc),(-36,0,.kccc),(48,0,.kcdd)]
  | .kccm => [(-32,8,.kcc),(36,9,.kcc),(-12,1,.kccc),(-36,0,.kccm),(16,1,.kcdd),(32,0,.kcdn),(8,8,.kcm),(16,0,.kddm)]
  | .kcdd => [(16,0,.kccc),(-68,0,.kcdd),(4,8,.kdd)]
  | .kcdn => [(8,1,.kccc),(16,0,.kccm),(-20,1,.kcdd),(-52,0,.kcdn),(-16,0,.kddm),(4,8,.kdn)]
  | .kchh => [(-8,1,.kach),(1,2,.kbbc),(4,1,.kbck),(8,1,.kbdh),(-20,0,.kchh),(4,0,.kckk),(16,0,.kdhk),(4,8,.khh)]
  | .kckk => [(1,2,.kaac),(4,1,.kach),(-8,1,.kadk),(-8,1,.kbck),(4,0,.kchh),(-20,0,.kckk),(-16,0,.kdhk),(4,8,.kkk)]
  | .kcmm => [(-24,1,.kccm),(4,2,.kcdd),(16,1,.kcdn),(-64,8,.kcm),(72,9,.kcm),(-36,0,.kcmm),(16,0,.kcnn),(16,1,.kddm),(32,0,.kdmn),(4,8,.kmm)]
  | .kcnn => [(4,2,.kccc),(16,1,.kccm),(-40,1,.kcdn),(16,0,.kcmm),(-36,0,.kcnn),(-32,0,.kdmn),(4,8,.knn)]
  | .kddm => [(16,0,.kccm),(-28,1,.kcdd),(-32,0,.kcdn),(-32,8,.kdd),(36,9,.kdd),(-36,0,.kddm)]
  | .kdhk => [(-1,2,.kabd),(4,1,.kach),(-6,1,.kadk),(-4,1,.kbck),(-6,1,.kbdh),(8,0,.kchh),(-8,0,.kckk),(-24,0,.kdhk)]
  | .kdmn => [(8,1,.kccm),(-4,2,.kcdd),(-28,1,.kcdn),(16,0,.kcmm),(-16,0,.kcnn),(-20,1,.kddm),(-52,0,.kdmn),(-32,8,.kdn),(36,9,.kdn)]
  | .kaaaa => [(-16,0,.kaaaa),(24,0,.kaabb)]
  | .kaabb => [(4,0,.kaaaa),(-32,0,.kaabb),(4,0,.kbbbb)]
  | .kbbbb => [(24,0,.kaabb),(-16,0,.kbbbb)]
  | .kcccc => [(16,8,.kccc),(-48,0,.kcccc),(96,0,.kccdd)]
  | .kcccm => [(-32,8,.kccc),(36,9,.kccc),(-12,1,.kcccc),(-48,0,.kcccm),(24,1,.kccdd),(48,0,.kccdn),(12,8,.kccm),(48,0,.kcddm)]
  | .kccdd => [(16,0,.kcccc),(-112,0,.kccdd),(8,8,.kcdd),(16,0,.kdddd)]
  | .kccdn => [(8,1,.kcccc),(16,0,.kcccm),(-28,1,.kccdd),(-80,0,.kccdn),(-32,0,.kcddm),(8,8,.kcdn),(16,0,.kdddn)]
  | .kccmm => [(-24,1,.kcccm),(4,2,.kccdd),(16,1,.kccdn),(-64,8,.kccm),(72,9,.kccm),(-48,0,.kccmm),(16,0,.kccnn),(32,1,.kcddm),(64,0,.kcdmn),(8,8,.kcmm),(16,0,.kddmm)]
  | .kccnn => [(4,2,.kcccc),(16,1,.kcccm),(-56,1,.kccdn),(16,0,.kccmm),(-48,0,.kccnn),(-64,0,.kcdmn),(8,8,.kcnn),(16,0,.kddnn)]
  | .kcddm => [(16,0,.kcccm),(-28,1,.kccdd),(-32,0,.kccdn),(-32,8,.kcdd),(36,9,.kcdd),(-80,0,.kcddm),(8,1,.kdddd),(16,0,.kdddn),(4,8,.kddm)]
  | .kcdmn => [(8,1,.kcccm),(-4,2,.kccdd),(-28,1,.kccdn),(16,0,.kccmm),(-16,0,.kccnn),(-28,1,.kcddm),(-80,0,.kcdmn),(-32,8,.kcdn),(36,9,.kcdn),(8,1,.kdddn),(-16,0,.kddmm),(16,0,.kddnn),(4,8,.kdmn)]
  | .kdddd => [(96,0,.kccdd),(-48,0,.kdddd)]
  | .kdddn => [(24,1,.kccdd),(48,0,.kccdn),(48,0,.kcddm),(-12,1,.kdddd),(-48,0,.kdddn)]
  | .kddmm => [(16,0,.kccmm),(-56,1,.kcddm),(-64,0,.kcdmn),(4,2,.kdddd),(16,1,.kdddn),(-64,8,.kddm),(72,9,.kddm),(-48,0,.kddmm),(16,0,.kddnn)]
  | .kddnn => [(4,2,.kccdd),(32,1,.kccdn),(16,0,.kccnn),(16,1,.kcddm),(64,0,.kcdmn),(-24,1,.kdddn),(16,0,.kddmm),(-48,0,.kddnn)]

def row (q : ℝ) (M : Vector) : List Term → ℝ
  | [] => 0
  | (a,j,k)::tail => (a:ℝ)/2*q^j*M k+row q M tail

def system (q : ℝ) (M : Vector) (i : Key) := row q M (terms i)

#print axioms degree

end Arc

end
end Landau.Sharp
