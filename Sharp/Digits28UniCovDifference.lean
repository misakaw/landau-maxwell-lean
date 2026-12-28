module
public import Sharp.Digits28UniCovData
public import Sharp.Digits28UniFactor
@[expose] public section
namespace Landau.Sharp.Digits
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Uni

namespace Cov
set_option maxRecDepth 6000
set_option maxHeartbeats 16000000

namespace Difference
open Term

def row : Row Key :=
  [(1312,8,.k1),(-2624,9,.k1),(1312,10,.k1),(-10384,12,.k1),(20768,13,.k1),
   (-10384,14,.k1),(36162,16,.k1),(-72324,17,.k1),(36162,18,.k1),(-71932,20,.k1),
   (143864,21,.k1),(-71932,22,.k1),(87770,24,.k1),(-175540,25,.k1),(87770,26,.k1),
   (-63344,28,.k1),(126688,29,.k1),(-63344,30,.k1),(19364,32,.k1),(-38728,33,.k1),
   (19364,34,.k1),(7832,36,.k1),(-15664,37,.k1),(7832,38,.k1),(-9788,40,.k1),
   (19576,41,.k1),(-9788,42,.k1),(3040,44,.k1),(-6080,45,.k1),(3040,46,.k1),
   (282,48,.k1),(-564,49,.k1),(282,50,.k1),(-380,52,.k1),(760,53,.k1),
   (-380,54,.k1),(66,56,.k1),(-132,57,.k1),(66,58,.k1),(2240,8,.kg),
   (-4480,9,.kg),(2240,10,.kg),(-15408,12,.kg),(30816,13,.kg),(-15408,14,.kg),
   (44496,16,.kg),(-88992,17,.kg),(44496,18,.kg),(-68832,20,.kg),(137664,21,.kg),
   (-68832,22,.kg),(58976,24,.kg),(-117952,25,.kg),(58976,26,.kg),(-23488,28,.kg),
   (46976,29,.kg),(-23488,30,.kg),(-1792,32,.kg),(3584,33,.kg),(-1792,34,.kg),
   (5344,36,.kg),(-10688,37,.kg),(5344,38,.kg),(-1568,40,.kg),(3136,41,.kg),
   (-1568,42,.kg),(-16,44,.kg),(32,45,.kg),(-16,46,.kg),(48,48,.kg),
   (-96,49,.kg),(48,50,.kg),(2336,8,.kgg),(-4672,9,.kgg),(2336,10,.kgg),
   (-13376,12,.kgg),(26752,13,.kgg),(-13376,14,.kgg),(30752,16,.kgg),(-61504,17,.kgg),
   (30752,18,.kgg),(-35200,20,.kgg),(70400,21,.kgg),(-35200,22,.kgg),(19104,24,.kgg),
   (-38208,25,.kgg),(19104,26,.kgg),(-2112,28,.kgg),(4224,29,.kgg),(-2112,30,.kgg),
   (-2080,32,.kgg),(4160,33,.kgg),(-2080,34,.kgg),(512,36,.kgg),(-1024,37,.kgg),
   (512,38,.kgg),(64,40,.kgg),(-128,41,.kgg),(64,42,.kgg),(6144,8,.kgj),
   (-12288,9,.kgj),(6144,10,.kgj),(-32256,12,.kgj),(64512,13,.kgj),(-32256,14,.kgj),
   (68160,16,.kgj),(-136320,17,.kgj),(68160,18,.kgj),(-71808,20,.kgj),(143616,21,.kgj),
   (-71808,22,.kgj),(35776,24,.kgj),(-71552,25,.kgj),(35776,26,.kgj),(-3328,28,.kgj),
   (6656,29,.kgj),(-3328,30,.kgj),(-3648,32,.kgj),(7296,33,.kgj),(-3648,34,.kgj),
   (896,36,.kgj),(-1792,37,.kgj),(896,38,.kgj),(64,40,.kgj),(-128,41,.kgj),
   (64,42,.kgj),(768,8,.khh),(-1536,9,.khh),(768,10,.khh),(-5760,12,.khh),
   (11520,13,.khh),(-5760,14,.khh),(15680,16,.khh),(-31360,17,.khh),(15680,18,.khh),
   (-19712,20,.khh),(39424,21,.khh),(-19712,22,.khh),(10432,24,.khh),(-20864,25,.khh),
   (10432,26,.khh),(384,28,.khh),(-768,29,.khh),(384,30,.khh),(-2368,32,.khh),
   (4736,33,.khh),(-2368,34,.khh),(512,36,.khh),(-1024,37,.khh),(512,38,.khh),
   (64,40,.khh),(-128,41,.khh),(64,42,.khh),(768,8,.kii),(-1536,9,.kii),
   (768,10,.kii),(-5760,12,.kii),(11520,13,.kii),(-5760,14,.kii),(15680,16,.kii),
   (-31360,17,.kii),(15680,18,.kii),(-19712,20,.kii),(39424,21,.kii),(-19712,22,.kii),
   (10432,24,.kii),(-20864,25,.kii),(10432,26,.kii),(384,28,.kii),(-768,29,.kii),
   (384,30,.kii),(-2368,32,.kii),(4736,33,.kii),(-2368,34,.kii),(512,36,.kii),
   (-1024,37,.kii),(512,38,.kii),(64,40,.kii),(-128,41,.kii),(64,42,.kii),
   (6144,8,.kjj),(-12288,9,.kjj),(6144,10,.kjj),(-32256,12,.kjj),(64512,13,.kjj),
   (-32256,14,.kjj),(68160,16,.kjj),(-136320,17,.kjj),(68160,18,.kjj),(-71808,20,.kjj),
   (143616,21,.kjj),(-71808,22,.kjj),(35776,24,.kjj),(-71552,25,.kjj),(35776,26,.kjj),
   (-3328,28,.kjj),(6656,29,.kjj),(-3328,30,.kjj),(-3648,32,.kjj),(7296,33,.kjj),
   (-3648,34,.kjj),(896,36,.kjj),(-1792,37,.kjj),(896,38,.kjj),(64,40,.kjj),
   (-128,41,.kjj),(64,42,.kjj),(6144,8,.kkk),(-12288,9,.kkk),(6144,10,.kkk),
   (-32256,12,.kkk),(64512,13,.kkk),(-32256,14,.kkk),(68160,16,.kkk),(-136320,17,.kkk),
   (68160,18,.kkk),(-71808,20,.kkk),(143616,21,.kkk),(-71808,22,.kkk),(35776,24,.kkk),
   (-71552,25,.kkk),(35776,26,.kkk),(-3328,28,.kkk),(6656,29,.kkk),(-3328,30,.kkk),
   (-3648,32,.kkk),(7296,33,.kkk),(-3648,34,.kkk),(896,36,.kkk),(-1792,37,.kkk),
   (896,38,.kkk),(64,40,.kkk),(-128,41,.kkk),(64,42,.kkk),(1792,8,.kggg),
   (-3584,9,.kggg),(1792,10,.kggg),(-6144,12,.kggg),(12288,13,.kggg),(-6144,14,.kggg),
   (7680,16,.kggg),(-15360,17,.kggg),(7680,18,.kggg),(-4096,20,.kggg),(8192,21,.kggg),
   (-4096,22,.kggg),(768,24,.kggg),(-1536,25,.kggg),(768,26,.kggg),(6144,8,.kggj),
   (-12288,9,.kggj),(6144,10,.kggj),(-22272,12,.kggj),(44544,13,.kggj),(-22272,14,.kggj),
   (29184,16,.kggj),(-58368,17,.kggj),(29184,18,.kggj),(-15360,20,.kggj),(30720,21,.kggj),
   (-15360,22,.kggj),(1536,24,.kggj),(-3072,25,.kggj),(1536,26,.kggj),(768,28,.kggj),
   (-1536,29,.kggj),(768,30,.kggj),(-2560,8,.kghh),(5120,9,.kghh),(-2560,10,.kghh),
   (9984,12,.kghh),(-19968,13,.kghh),(9984,14,.kghh),(-13824,16,.kghh),(27648,17,.kghh),
   (-13824,18,.kghh),(7168,20,.kghh),(-14336,21,.kghh),(7168,22,.kghh),(-768,28,.kghh),
   (1536,29,.kghh),(-768,30,.kghh),(1792,8,.kgii),(-3584,9,.kgii),(1792,10,.kgii),
   (-6144,12,.kgii),(12288,13,.kgii),(-6144,14,.kgii),(7680,16,.kgii),(-15360,17,.kgii),
   (7680,18,.kgii),(-4096,20,.kgii),(8192,21,.kgii),(-4096,22,.kgii),(768,24,.kgii),
   (-1536,25,.kgii),(768,26,.kgii),(6144,8,.kgjj),(-12288,9,.kgjj),(6144,10,.kgjj),
   (-22272,12,.kgjj),(44544,13,.kgjj),(-22272,14,.kgjj),(29184,16,.kgjj),(-58368,17,.kgjj),
   (29184,18,.kgjj),(-15360,20,.kgjj),(30720,21,.kgjj),(-15360,22,.kgjj),(1536,24,.kgjj),
   (-3072,25,.kgjj),(1536,26,.kgjj),(768,28,.kgjj),(-1536,29,.kgjj),(768,30,.kgjj),
   (6144,8,.kgkk),(-12288,9,.kgkk),(6144,10,.kgkk),(-22272,12,.kgkk),(44544,13,.kgkk),
   (-22272,14,.kgkk),(29184,16,.kgkk),(-58368,17,.kgkk),(29184,18,.kgkk),(-15360,20,.kgkk),
   (30720,21,.kgkk),(-15360,22,.kgkk),(1536,24,.kgkk),(-3072,25,.kgkk),(1536,26,.kgkk),
   (768,28,.kgkk),(-1536,29,.kgkk),(768,30,.kgkk),(-4352,8,.khhj),(8704,9,.khhj),
   (-4352,10,.khhj),(16128,12,.khhj),(-32256,13,.khhj),(16128,14,.khhj),(-21504,16,.khhj),
   (43008,17,.khhj),(-21504,18,.khhj),(11264,20,.khhj),(-22528,21,.khhj),(11264,22,.khhj),
   (-768,24,.khhj),(1536,25,.khhj),(-768,26,.khhj),(-768,28,.khhj),(1536,29,.khhj),
   (-768,30,.khhj),(-8704,8,.khik),(17408,9,.khik),(-8704,10,.khik),(32256,12,.khik),
   (-64512,13,.khik),(32256,14,.khik),(-43008,16,.khik),(86016,17,.khik),(-43008,18,.khik),
   (22528,20,.khik),(-45056,21,.khik),(22528,22,.khik),(-1536,24,.khik),(3072,25,.khik),
   (-1536,26,.khik),(-1536,28,.khik),(3072,29,.khik),(-1536,30,.khik),(4352,8,.kiij),
   (-8704,9,.kiij),(4352,10,.kiij),(-16128,12,.kiij),(32256,13,.kiij),(-16128,14,.kiij),
   (21504,16,.kiij),(-43008,17,.kiij),(21504,18,.kiij),(-11264,20,.kiij),(22528,21,.kiij),
   (-11264,22,.kiij),(768,24,.kiij),(-1536,25,.kiij),(768,26,.kiij),(768,28,.kiij),
   (-1536,29,.kiij),(768,30,.kiij),(1024,8,.kgggg),(-2048,9,.kgggg),(1024,10,.kgggg),
   (-2048,12,.kgggg),(4096,13,.kgggg),(-2048,14,.kgggg),(1024,16,.kgggg),(-2048,17,.kgggg),
   (1024,18,.kgggg),(2048,8,.kgggj),(-4096,9,.kgggj),(2048,10,.kgggj),(-4096,12,.kgggj),
   (8192,13,.kgggj),(-4096,14,.kgggj),(2048,16,.kgggj),(-4096,17,.kgggj),(2048,18,.kgggj),
   (2048,8,.kgghh),(-4096,9,.kgghh),(2048,10,.kgghh),(-4096,12,.kgghh),(8192,13,.kgghh),
   (-4096,14,.kgghh),(2048,16,.kgghh),(-4096,17,.kgghh),(2048,18,.kgghh),(2048,8,.kggii),
   (-4096,9,.kggii),(2048,10,.kggii),(-4096,12,.kggii),(8192,13,.kggii),(-4096,14,.kggii),
   (2048,16,.kggii),(-4096,17,.kggii),(2048,18,.kggii),(3072,8,.kggjj),(-6144,9,.kggjj),
   (3072,10,.kggjj),(-6144,12,.kggjj),(12288,13,.kggjj),(-6144,14,.kggjj),(3072,16,.kggjj),
   (-6144,17,.kggjj),(3072,18,.kggjj),(2048,8,.kggkk),(-4096,9,.kggkk),(2048,10,.kggkk),
   (-4096,12,.kggkk),(8192,13,.kggkk),(-4096,14,.kggkk),(2048,16,.kggkk),(-4096,17,.kggkk),
   (2048,18,.kggkk),(2048,8,.kghhj),(-4096,9,.kghhj),(2048,10,.kghhj),(-4096,12,.kghhj),
   (8192,13,.kghhj),(-4096,14,.kghhj),(2048,16,.kghhj),(-4096,17,.kghhj),(2048,18,.kghhj),
   (2048,8,.kgiij),(-4096,9,.kgiij),(2048,10,.kgiij),(-4096,12,.kgiij),(8192,13,.kgiij),
   (-4096,14,.kgiij),(2048,16,.kgiij),(-4096,17,.kgiij),(2048,18,.kgiij),(2048,8,.kgjjj),
   (-4096,9,.kgjjj),(2048,10,.kgjjj),(-4096,12,.kgjjj),(8192,13,.kgjjj),(-4096,14,.kgjjj),
   (2048,16,.kgjjj),(-4096,17,.kgjjj),(2048,18,.kgjjj),(2048,8,.kgjkk),(-4096,9,.kgjkk),
   (2048,10,.kgjkk),(-4096,12,.kgjkk),(8192,13,.kgjkk),(-4096,14,.kgjkk),(2048,16,.kgjkk),
   (-4096,17,.kgjkk),(2048,18,.kgjkk),(1024,8,.khhhh),(-2048,9,.khhhh),(1024,10,.khhhh),
   (-2048,12,.khhhh),(4096,13,.khhhh),(-2048,14,.khhhh),(1024,16,.khhhh),(-2048,17,.khhhh),
   (1024,18,.khhhh),(2048,8,.khhii),(-4096,9,.khhii),(2048,10,.khhii),(-4096,12,.khhii),
   (8192,13,.khhii),(-4096,14,.khhii),(2048,16,.khhii),(-4096,17,.khhii),(2048,18,.khhii),
   (2048,8,.khhjj),(-4096,9,.khhjj),(2048,10,.khhjj),(-4096,12,.khhjj),(8192,13,.khhjj),
   (-4096,14,.khhjj),(2048,16,.khhjj),(-4096,17,.khhjj),(2048,18,.khhjj),(2048,8,.khhkk),
   (-4096,9,.khhkk),(2048,10,.khhkk),(-4096,12,.khhkk),(8192,13,.khhkk),(-4096,14,.khhkk),
   (2048,16,.khhkk),(-4096,17,.khhkk),(2048,18,.khhkk),(1024,8,.kiiii),(-2048,9,.kiiii),
   (1024,10,.kiiii),(-2048,12,.kiiii),(4096,13,.kiiii),(-2048,14,.kiiii),(1024,16,.kiiii),
   (-2048,17,.kiiii),(1024,18,.kiiii),(2048,8,.kiijj),(-4096,9,.kiijj),(2048,10,.kiijj),
   (-4096,12,.kiijj),(8192,13,.kiijj),(-4096,14,.kiijj),(2048,16,.kiijj),(-4096,17,.kiijj),
   (2048,18,.kiijj),(2048,8,.kiikk),(-4096,9,.kiikk),(2048,10,.kiikk),(-4096,12,.kiikk),
   (8192,13,.kiikk),(-4096,14,.kiikk),(2048,16,.kiikk),(-4096,17,.kiikk),(2048,18,.kiikk),
   (1024,8,.kjjjj),(-2048,9,.kjjjj),(1024,10,.kjjjj),(-2048,12,.kjjjj),(4096,13,.kjjjj),
   (-2048,14,.kjjjj),(1024,16,.kjjjj),(-2048,17,.kjjjj),(1024,18,.kjjjj),(2048,8,.kjjkk),
   (-4096,9,.kjjkk),(2048,10,.kjjkk),(-4096,12,.kjjkk),(8192,13,.kjjkk),(-4096,14,.kjjkk),
   (2048,16,.kjjkk),(-4096,17,.kjjkk),(2048,18,.kjjkk),(1024,8,.kkkkk),(-2048,9,.kkkkk),
   (1024,10,.kkkkk),(-2048,12,.kkkkk),(4096,13,.kkkkk),(-2048,14,.kkkkk),(1024,16,.kkkkk),
   (-2048,17,.kkkkk),(1024,18,.kkkkk)]

def poly : Series :=
  [(505120,8),(-1010240,9),(505120,10),(-3997840,12),
   (7995680,13),(-3997840,14),(14045218,16),(-28090436,17),
   (12320418,18),(3449600,19),(-28357756,20),(53265912,21),
   (-15113756,22),(-23038400,23),(34904842,24),(-46771284,25),
   (-9359350,26),(65489984,27),(-24265424,28),(-16959136,29),
   (60317456,30),(-103675776,31),(4643668,32),(94388440,33),
   (-97227820,34),(100067200,35),(7687768,36),(-115442736,37),
   (87478040,38),(-59513344,39),(-9309596,40),(78132536,41),
   (-48634780,42),(19137024,43),(7284192,44),(-33705408,45),
   (16753312,46),(198784,47),(-4821478,48),(9444172,49),
   (-3019878,50),(-3404416,51),(1894980,52),(-385544,53),
   (-491740,54),(1369024,55),(-49294,56),(-1270436,57),
   (615538,58),(39360,59),(-169632,60),(299904,61),
   (-90432,62),(-119040,63),(-19344,64),(157728,65),
   (-78864,66),(24576,68),(-49152,69),(24576,70)]

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 24000 in
theorem collapse :
    agrees (2^152) data.powers row (1*data.den) poly 385 = true := by
  rfl

def factor : Term := (den X*low X*high X)^2

set_option exponentiation.threshold 1536 in
set_option maxRecDepth 6000 in
set_option maxHeartbeats 12000000 in
theorem positive :
    verify ⟨2^1056,118⟩ band dummy (subtest factor 63 100 385 poly) = true := by
  rfl

theorem bound {q : ℝ} (hq : q ∈ Set.Icc (76/77:ℝ) 1) :
    weighted q (data.sol q) row / 1 ≤ 63*factor.eval q 0 / 100 := by
  have hh := target (T:=data) (c:=1) (by decide) (by decide) (by decide)
    (by decide) collapse positive hq
  norm_num only [Nat.cast_ofNat,Nat.cast_one] at hh
  exact hh

#print axioms collapse
#print axioms positive
#print axioms bound

end Difference

namespace Trace
open Term

def row : Row Key :=
  [(4,0,.k1),(-9,4,.k1),(5,8,.k1),(1,12,.k1),(-1,16,.k1),
   (2,0,.kg),(-2,4,.kg)]

def poly : Series :=
  [(4,0),(-9,4),(5,8),(-4,10),
   (5,12),(4,14),(-5,16)]

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 24000 in
theorem collapse :
    agrees (2^152) data.powers row (2*data.den) poly 2 = true := by
  rfl

def factor : Term := low X*high X

set_option exponentiation.threshold 1536 in
set_option maxRecDepth 6000 in
set_option maxHeartbeats 12000000 in
theorem positive :
    verify ⟨2^1056,118⟩ band dummy (subtest factor 7 4 2 poly) = true := by
  rfl

theorem bound {q : ℝ} (hq : q ∈ Set.Icc (76/77:ℝ) 1) :
    weighted q (data.sol q) row / 2 ≤ 7*factor.eval q 0 / 4 := by
  have hh := target (T:=data) (c:=2) (by decide) (by decide) (by decide)
    (by decide) collapse positive hq
  norm_num only [Nat.cast_ofNat,Nat.cast_one] at hh
  exact hh

#print axioms collapse
#print axioms positive
#print axioms bound

end Trace

namespace TraceSq
open Term

def row : Row Key :=
  [(16,0,.k1),(-72,4,.k1),(121,8,.k1),(-82,12,.k1),(-1,16,.k1),
   (28,20,.k1),(-9,24,.k1),(-2,28,.k1),(1,32,.k1),(16,0,.kg),
   (-52,4,.kg),(56,8,.kg),(-16,12,.kg),(-8,16,.kg),(4,20,.kg),
   (4,0,.kgg),(-8,4,.kgg),(4,8,.kgg)]

def poly : Series :=
  [(560,0),(-2520,4),(4239,8),(-1120,10),
   (-1758,12),(3656,14),(-3671,16),(-3952,18),
   (4900,20),(1216,22),(-1631,24),(400,26),
   (-142,28),(-200,30),(-73,32),(96,36)]

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 24000 in
theorem collapse :
    agrees (2^152) data.powers row (4*data.den) poly 140 = true := by
  rfl

def factor : Term := (low X*high X)^2

set_option exponentiation.threshold 1536 in
set_option maxRecDepth 6000 in
set_option maxHeartbeats 12000000 in
theorem positive :
    verify ⟨2^1056,118⟩ band dummy (subtest factor 9 2 140 poly) = true := by
  rfl

theorem bound {q : ℝ} (hq : q ∈ Set.Icc (76/77:ℝ) 1) :
    weighted q (data.sol q) row / 4 ≤ 9*factor.eval q 0 / 2 := by
  have hh := target (T:=data) (c:=4) (by decide) (by decide) (by decide)
    (by decide) collapse positive hq
  norm_num only [Nat.cast_ofNat,Nat.cast_one] at hh
  exact hh

#print axioms collapse
#print axioms positive
#print axioms bound

end TraceSq

end Cov

end Uni

end
end Landau.Sharp.Digits
