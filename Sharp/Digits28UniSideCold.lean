module
public import Sharp.Digits28UniSideData
public import Sharp.Digits28UniFactor
@[expose] public section
namespace Landau.Sharp.Digits
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Uni

namespace Side
set_option maxRecDepth 6000
set_option maxHeartbeats 16000000

namespace Cold
open Term

def row : Row Key :=
  [(288,8,.kaa),(-576,9,.kaa),(288,10,.kaa),(-456,12,.kaa),(912,13,.kaa),
   (-456,14,.kaa),(-40,16,.kaa),(80,17,.kaa),(-40,18,.kaa),(240,20,.kaa),
   (-480,21,.kaa),(240,22,.kaa),(16,24,.kaa),(-32,25,.kaa),(16,26,.kaa),
   (-40,28,.kaa),(80,29,.kaa),(-40,30,.kaa),(-8,32,.kaa),(16,33,.kaa),
   (-8,34,.kaa),(-384,4,.kad),(384,5,.kad),(1120,8,.kad),(-1120,9,.kad),
   (-928,12,.kad),(928,13,.kad),(-64,16,.kad),(64,17,.kad),(320,20,.kad),
   (-320,21,.kad),(-32,24,.kad),(32,25,.kad),(-32,28,.kad),(32,29,.kad),
   (512,8,.kbb),(-1024,9,.kbb),(512,10,.kbb),(-2176,12,.kbb),(4352,13,.kbb),
   (-2176,14,.kbb),(3456,16,.kbb),(-6912,17,.kbb),(3456,18,.kbb),(-2304,20,.kbb),
   (4608,21,.kbb),(-2304,22,.kbb),(256,24,.kbb),(-512,25,.kbb),(256,26,.kbb),
   (384,28,.kbb),(-768,29,.kbb),(384,30,.kbb),(-128,32,.kbb),(256,33,.kbb),
   (-128,34,.kbb),(512,4,.kbe),(-512,5,.kbe),(-2176,8,.kbe),(2176,9,.kbe),
   (3456,12,.kbe),(-3456,13,.kbe),(-2304,16,.kbe),(2304,17,.kbe),(256,20,.kbe),
   (-256,21,.kbe),(384,24,.kbe),(-384,25,.kbe),(-128,28,.kbe),(128,29,.kbe),
   (512,8,.kcc),(-1024,9,.kcc),(512,10,.kcc),(-2176,12,.kcc),(4352,13,.kcc),
   (-2176,14,.kcc),(3456,16,.kcc),(-6912,17,.kcc),(3456,18,.kcc),(-2304,20,.kcc),
   (4608,21,.kcc),(-2304,22,.kcc),(256,24,.kcc),(-512,25,.kcc),(256,26,.kcc),
   (384,28,.kcc),(-768,29,.kcc),(384,30,.kcc),(-128,32,.kcc),(256,33,.kcc),
   (-128,34,.kcc),(512,4,.kcf),(-512,5,.kcf),(-2176,8,.kcf),(2176,9,.kcf),
   (3456,12,.kcf),(-3456,13,.kcf),(-2304,16,.kcf),(2304,17,.kcf),(256,20,.kcf),
   (-256,21,.kcf),(384,24,.kcf),(-384,25,.kcf),(-128,28,.kcf),(128,29,.kcf),
   (128,0,.kdd),(-544,4,.kdd),(864,8,.kdd),(-576,12,.kdd),(64,16,.kdd),
   (96,20,.kdd),(-32,24,.kdd),(128,0,.kee),(-544,4,.kee),(864,8,.kee),
   (-576,12,.kee),(64,16,.kee),(96,20,.kee),(-32,24,.kee),(128,0,.kff),
   (-544,4,.kff),(864,8,.kff),(-576,12,.kff),(64,16,.kff),(96,20,.kff),
   (-32,24,.kff),(-288,8,.kaag),(576,9,.kaag),(-288,10,.kaag),(96,12,.kaag),
   (-192,13,.kaag),(96,14,.kaag),(160,16,.kaag),(-320,17,.kaag),(160,18,.kaag),
   (32,20,.kaag),(-64,21,.kaag),(32,22,.kaag),(768,8,.kabh),(-1536,9,.kabh),
   (768,10,.kabh),(-1280,12,.kabh),(2560,13,.kabh),(-1280,14,.kabh),(256,16,.kabh),
   (-512,17,.kabh),(256,18,.kabh),(256,20,.kabh),(-512,21,.kabh),(256,22,.kabh),
   (768,8,.kaci),(-1536,9,.kaci),(768,10,.kaci),(-1280,12,.kaci),(2560,13,.kaci),
   (-1280,14,.kaci),(256,16,.kaci),(-512,17,.kaci),(256,18,.kaci),(256,20,.kaci),
   (-512,21,.kaci),(256,22,.kaci),(384,4,.kadg),(-384,5,.kadg),(-640,8,.kadg),
   (640,9,.kadg),(128,12,.kadg),(-128,13,.kadg),(128,16,.kadg),(-128,17,.kadg),
   (384,4,.kaeh),(-384,5,.kaeh),(-640,8,.kaeh),(640,9,.kaeh),(128,12,.kaeh),
   (-128,13,.kaeh),(128,16,.kaeh),(-128,17,.kaeh),(384,4,.kafi),(-384,5,.kafi),
   (-640,8,.kafi),(640,9,.kafi),(128,12,.kafi),(-128,13,.kafi),(128,16,.kafi),
   (-128,17,.kafi),(-512,8,.kbbj),(1024,9,.kbbj),(-512,10,.kbbj),(1536,12,.kbbj),
   (-3072,13,.kbbj),(1536,14,.kbbj),(-1536,16,.kbbj),(3072,17,.kbbj),(-1536,18,.kbbj),
   (512,20,.kbbj),(-1024,21,.kbbj),(512,22,.kbbj),(-1024,8,.kbck),(2048,9,.kbck),
   (-1024,10,.kbck),(3072,12,.kbck),(-6144,13,.kbck),(3072,14,.kbck),(-3072,16,.kbck),
   (6144,17,.kbck),(-3072,18,.kbck),(1024,20,.kbck),(-2048,21,.kbck),(1024,22,.kbck),
   (-512,4,.kbdh),(512,5,.kbdh),(1536,8,.kbdh),(-1536,9,.kbdh),(-1536,12,.kbdh),
   (1536,13,.kbdh),(512,16,.kbdh),(-512,17,.kbdh),(-512,4,.kbej),(512,5,.kbej),
   (1536,8,.kbej),(-1536,9,.kbej),(-1536,12,.kbej),(1536,13,.kbej),(512,16,.kbej),
   (-512,17,.kbej),(-512,4,.kbfk),(512,5,.kbfk),(1536,8,.kbfk),(-1536,9,.kbfk),
   (-1536,12,.kbfk),(1536,13,.kbfk),(512,16,.kbfk),(-512,17,.kbfk),(512,8,.kccg),
   (-1024,9,.kccg),(512,10,.kccg),(-1536,12,.kccg),(3072,13,.kccg),(-1536,14,.kccg),
   (1536,16,.kccg),(-3072,17,.kccg),(1536,18,.kccg),(-512,20,.kccg),(1024,21,.kccg),
   (-512,22,.kccg),(512,8,.kccj),(-1024,9,.kccj),(512,10,.kccj),(-1536,12,.kccj),
   (3072,13,.kccj),(-1536,14,.kccj),(1536,16,.kccj),(-3072,17,.kccj),(1536,18,.kccj),
   (-512,20,.kccj),(1024,21,.kccj),(-512,22,.kccj),(-512,4,.kcdi),(512,5,.kcdi),
   (1536,8,.kcdi),(-1536,9,.kcdi),(-1536,12,.kcdi),(1536,13,.kcdi),(512,16,.kcdi),
   (-512,17,.kcdi),(-512,4,.kcek),(512,5,.kcek),(1536,8,.kcek),(-1536,9,.kcek),
   (-1536,12,.kcek),(1536,13,.kcek),(512,16,.kcek),(-512,17,.kcek),(512,4,.kcfg),
   (-512,5,.kcfg),(-1536,8,.kcfg),(1536,9,.kcfg),(1536,12,.kcfg),(-1536,13,.kcfg),
   (-512,16,.kcfg),(512,17,.kcfg),(512,4,.kcfj),(-512,5,.kcfj),(-1536,8,.kcfj),
   (1536,9,.kcfj),(1536,12,.kcfj),(-1536,13,.kcfj),(-512,16,.kcfj),(512,17,.kcfj),
   (-128,0,.kddg),(384,4,.kddg),(-384,8,.kddg),(128,12,.kddg),(-256,0,.kdeh),
   (768,4,.kdeh),(-768,8,.kdeh),(256,12,.kdeh),(-256,0,.kdfi),(768,4,.kdfi),
   (-768,8,.kdfi),(256,12,.kdfi),(-128,0,.keej),(384,4,.keej),(-384,8,.keej),
   (128,12,.keej),(-256,0,.kefk),(768,4,.kefk),(-768,8,.kefk),(256,12,.kefk),
   (128,0,.kffg),(-384,4,.kffg),(384,8,.kffg),(-128,12,.kffg),(128,0,.kffj),
   (-384,4,.kffj),(384,8,.kffj),(-128,12,.kffj)]

def poly : Series :=
  [(173880,4),(-322560,5),(147840,6),(-899652,8),
   (1690368,9),(-786720,10),(2090916,12),(-4002624,13),
   (1435200,14),(940800,15),(-3184620,16),(5290896,17),
   (-877576,18),(-3217760,19),(3088716,20),(-3280944,21),
   (-509824,22),(4030480,23),(-1418676,24),(-309600,25),
   (1234904,26),(-2314960,27),(-131068,28),(1905504,29),
   (-1028544,30),(443296,31),(467900,32),(-1228080,33),
   (474600,34),(195328,35),(-169492,36),(144144,37),
   (-33792,38),(-76464,39),(-66648,40),(209664,41),
   (-104472,42),(-720,43),(59112,44),(-117504,45),
   (58752,46),(-10368,48),(20736,49),(-10368,50)]

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 24000 in
theorem collapse :
    agrees (2^152) data.powers row (1*data.den) poly 315 = true := by
  rfl

def factor : Term := den X^2*low X*high X

set_option exponentiation.threshold 1536 in
set_option maxRecDepth 6000 in
set_option maxHeartbeats 12000000 in
theorem positive :
    verify ⟨2^1056,118⟩ band dummy (subtest factor 59 100 315 poly) = true := by
  rfl

theorem bound {q : ℝ} (hq : q ∈ Set.Icc (76/77:ℝ) 1) :
    weighted q (data.sol q) row / 1 ≤ 59*factor.eval q 0 / 100 := by
  have hh := target (T:=data) (c:=1) (by decide) (by decide) (by decide)
    (by decide) collapse positive hq
  norm_num only [Nat.cast_ofNat,Nat.cast_one] at hh
  exact hh

#print axioms collapse
#print axioms positive
#print axioms bound

end Cold

namespace Angle
open Term

def row : Row Key :=
  [(4,0,.kaa),(-9,4,.kaa),(5,8,.kaa),(1,12,.kaa),(-1,16,.kaa),
   (4,0,.kbb),(-9,4,.kbb),(5,8,.kbb),(1,12,.kbb),(-1,16,.kbb),
   (4,0,.kcc),(-9,4,.kcc),(5,8,.kcc),(1,12,.kcc),(-1,16,.kcc),
   (-4,0,.kaag),(4,4,.kaag),(-8,0,.kabh),(8,4,.kabh),(-8,0,.kaci),
   (8,4,.kaci),(-4,0,.kbbj),(4,4,.kbbj),(-8,0,.kbck),(8,4,.kbck),
   (4,0,.kccg),(-4,4,.kccg),(4,0,.kccj),(-4,4,.kccj)]

def poly : Series :=
  [(28,4),(-67,8),(39,12),(7,16),
   (-7,20),(4,22),(-4,26)]

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 24000 in
theorem collapse :
    agrees (2^152) data.powers row (2*data.den) poly 14 = true := by
  rfl

def factor : Term := low X*high X

set_option exponentiation.threshold 1536 in
set_option maxRecDepth 6000 in
set_option maxHeartbeats 12000000 in
theorem positive :
    verify ⟨2^1056,118⟩ band dummy (subtest factor 5 3 14 poly) = true := by
  rfl

theorem bound {q : ℝ} (hq : q ∈ Set.Icc (76/77:ℝ) 1) :
    weighted q (data.sol q) row / 2 ≤ 5*factor.eval q 0 / 3 := by
  have hh := target (T:=data) (c:=2) (by decide) (by decide) (by decide)
    (by decide) collapse positive hq
  norm_num only [Nat.cast_ofNat,Nat.cast_one] at hh
  exact hh

#print axioms collapse
#print axioms positive
#print axioms bound

end Angle

namespace Direct
open Term

def row : Row Key :=
  [(32,8,.kaa),(-64,9,.kaa),(32,10,.kaa),(-320,12,.kaa),(640,13,.kaa),
   (-320,14,.kaa),(800,16,.kaa),(-1600,17,.kaa),(800,18,.kaa),(128,4,.kad),
   (-128,5,.kad),(-768,8,.kad),(768,9,.kad),(640,12,.kad),(-640,13,.kad),
   (128,0,.kdd),(-256,4,.kdd),(128,8,.kdd)]

def poly : Series :=
  [(552,4),(-1024,5),(480,6),(-1360,8),
   (2560,9),(-4384,10),(6400,11),(-1120,12),
   (-4160,13),(9024,14),(-14080,15),(5520,16),
   (3200,17),(-8640,18),(14144,19),(-6312,20),
   (-1600,21),(4320,22),(-7040,23),(3520,24),
   (-800,26),(1600,27),(-800,28)]

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 24000 in
theorem collapse :
    agrees (2^152) data.powers row (1*data.den) poly 3 = true := by
  rfl

def factor : Term := scale X*den X^2

set_option exponentiation.threshold 1536 in
set_option maxRecDepth 6000 in
set_option maxHeartbeats 12000000 in
theorem positive :
    verify ⟨2^1056,118⟩ band dummy (subtest factor 89 1000 3 poly) = true := by
  rfl

theorem bound {q : ℝ} (hq : q ∈ Set.Icc (76/77:ℝ) 1) :
    weighted q (data.sol q) row / 1 ≤ 89*factor.eval q 0 / 1000 := by
  have hh := target (T:=data) (c:=1) (by decide) (by decide) (by decide)
    (by decide) collapse positive hq
  norm_num only [Nat.cast_ofNat,Nat.cast_one] at hh
  exact hh

#print axioms collapse
#print axioms positive
#print axioms bound

end Direct

namespace Fourth
open Term

def row : Row Key :=
  [(4,0,.kaaaa)]

def poly : Series :=
  [(28,8),(-40,14),(12,28)]

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 24000 in
theorem collapse :
    agrees (2^152) data.powers row (1*data.den) poly 35 = true := by
  rfl

def factor : Term := scale X^2

set_option exponentiation.threshold 1536 in
set_option maxRecDepth 6000 in
set_option maxHeartbeats 12000000 in
theorem positive :
    verify ⟨2^1056,118⟩ band dummy (subtest factor 3 1 35 poly) = true := by
  rfl

theorem bound {q : ℝ} (hq : q ∈ Set.Icc (76/77:ℝ) 1) :
    weighted q (data.sol q) row / 1 ≤ 3*factor.eval q 0 / 1 := by
  have hh := target (T:=data) (c:=1) (by decide) (by decide) (by decide)
    (by decide) collapse positive hq
  norm_num only [Nat.cast_ofNat,Nat.cast_one] at hh
  exact hh

#print axioms collapse
#print axioms positive
#print axioms bound

end Fourth

end Side

end Uni

end
end Landau.Sharp.Digits
