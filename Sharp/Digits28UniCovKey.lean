module
public import Sharp.Digits28UniValue
public import Mathlib.Tactic.DeriveFintype
@[expose] public section
namespace Landau.Sharp.Digits
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Uni

namespace Cov
set_option maxRecDepth 6000
set_option maxHeartbeats 16000000

/-- The first five letters a–e denote the five independent entries of the clock derivative of N. The letters g–k denote the corresponding entries of N. Letter f is unused. -/
inductive Key
  | k1 | ka | kd | kg | kj | kaa | kad
  | kag | kaj | kbb | kbh | kcc | kci | kdd
  | kdg | kdj | kee | kek | kgg | kgj | khh
  | kii | kjj | kkk | kaag | kaaj | kabh | kaci
  | kadg | kadj | kaek | kagg | kagj | kahh | kaii
  | kajj | kakk | kbbg | kbbj | kbck | kbdh | kbei
  | kbgh | kbhj | kbik | kccg | kccj | kcdi | kceh
  | kcgi | kchk | kcij | kddg | kddj | kdek | kdgg
  | kdgj | kdhh | kdii | kdjj | kdkk | keeg | keej
  | kegk | kehi | kejk | kggg | kggj | kghh | kgii
  | kgjj | kgkk | khhj | khik | kiij | kjjj | kjkk
  | kaagg | kaagj | kaahh | kaaii | kaajj | kaakk | kabgh
  | kabhj | kabik | kacgi | kachk | kacij | kadgg | kadgj
  | kadhh | kadii | kadjj | kadkk | kaegk | kaehi | kaejk
  | kaggg | kaggj | kaghh | kagii | kagjj | kagkk | kahhj
  | kahik | kaiij | kajjj | kajkk | kbbgg | kbbgj | kbbhh
  | kbbii | kbbjj | kbbkk | kbcgk | kbchi | kbcjk | kbdgh
  | kbdhj | kbdik | kbegi | kbehk | kbeij | kbggh | kbghj
  | kbgik | kbhhh | kbhii | kbhjj | kbhkk | kbijk | kccgg
  | kccgj | kcchh | kccii | kccjj | kcckk | kcdgi | kcdhk
  | kcdij | kcegh | kcehj | kceik | kcggi | kcghk | kcgij
  | kchhi | kchjk | kciii | kcijj | kcikk | kddgg | kddgj
  | kddhh | kddii | kddjj | kddkk | kdegk | kdehi | kdejk
  | kdggg | kdggj | kdghh | kdgii | kdgjj | kdgkk | kdhhj
  | kdhik | kdiij | kdjjj | kdjkk | keegg | keegj | keehh
  | keeii | keejj | keekk | keggk | keghi | kegjk | kehhk
  | kehij | keiik | kejjk | kekkk | kgggg | kgggj | kgghh
  | kggii | kggjj | kggkk | kghhj | kghik | kgiij | kgjjj
  | kgjkk | khhhh | khhii | khhjj | khhkk | khijk | kiiii
  | kiijj | kiikk | kjjjj | kjjkk | kkkkk
  deriving DecidableEq, Fintype

def indices : Key → List ℕ
  | .k1 => []
  | .ka => [0]
  | .kd => [3]
  | .kg => [6]
  | .kj => [9]
  | .kaa => [0,0]
  | .kad => [0,3]
  | .kag => [0,6]
  | .kaj => [0,9]
  | .kbb => [1,1]
  | .kbh => [1,7]
  | .kcc => [2,2]
  | .kci => [2,8]
  | .kdd => [3,3]
  | .kdg => [3,6]
  | .kdj => [3,9]
  | .kee => [4,4]
  | .kek => [4,10]
  | .kgg => [6,6]
  | .kgj => [6,9]
  | .khh => [7,7]
  | .kii => [8,8]
  | .kjj => [9,9]
  | .kkk => [10,10]
  | .kaag => [0,0,6]
  | .kaaj => [0,0,9]
  | .kabh => [0,1,7]
  | .kaci => [0,2,8]
  | .kadg => [0,3,6]
  | .kadj => [0,3,9]
  | .kaek => [0,4,10]
  | .kagg => [0,6,6]
  | .kagj => [0,6,9]
  | .kahh => [0,7,7]
  | .kaii => [0,8,8]
  | .kajj => [0,9,9]
  | .kakk => [0,10,10]
  | .kbbg => [1,1,6]
  | .kbbj => [1,1,9]
  | .kbck => [1,2,10]
  | .kbdh => [1,3,7]
  | .kbei => [1,4,8]
  | .kbgh => [1,6,7]
  | .kbhj => [1,7,9]
  | .kbik => [1,8,10]
  | .kccg => [2,2,6]
  | .kccj => [2,2,9]
  | .kcdi => [2,3,8]
  | .kceh => [2,4,7]
  | .kcgi => [2,6,8]
  | .kchk => [2,7,10]
  | .kcij => [2,8,9]
  | .kddg => [3,3,6]
  | .kddj => [3,3,9]
  | .kdek => [3,4,10]
  | .kdgg => [3,6,6]
  | .kdgj => [3,6,9]
  | .kdhh => [3,7,7]
  | .kdii => [3,8,8]
  | .kdjj => [3,9,9]
  | .kdkk => [3,10,10]
  | .keeg => [4,4,6]
  | .keej => [4,4,9]
  | .kegk => [4,6,10]
  | .kehi => [4,7,8]
  | .kejk => [4,9,10]
  | .kggg => [6,6,6]
  | .kggj => [6,6,9]
  | .kghh => [6,7,7]
  | .kgii => [6,8,8]
  | .kgjj => [6,9,9]
  | .kgkk => [6,10,10]
  | .khhj => [7,7,9]
  | .khik => [7,8,10]
  | .kiij => [8,8,9]
  | .kjjj => [9,9,9]
  | .kjkk => [9,10,10]
  | .kaagg => [0,0,6,6]
  | .kaagj => [0,0,6,9]
  | .kaahh => [0,0,7,7]
  | .kaaii => [0,0,8,8]
  | .kaajj => [0,0,9,9]
  | .kaakk => [0,0,10,10]
  | .kabgh => [0,1,6,7]
  | .kabhj => [0,1,7,9]
  | .kabik => [0,1,8,10]
  | .kacgi => [0,2,6,8]
  | .kachk => [0,2,7,10]
  | .kacij => [0,2,8,9]
  | .kadgg => [0,3,6,6]
  | .kadgj => [0,3,6,9]
  | .kadhh => [0,3,7,7]
  | .kadii => [0,3,8,8]
  | .kadjj => [0,3,9,9]
  | .kadkk => [0,3,10,10]
  | .kaegk => [0,4,6,10]
  | .kaehi => [0,4,7,8]
  | .kaejk => [0,4,9,10]
  | .kaggg => [0,6,6,6]
  | .kaggj => [0,6,6,9]
  | .kaghh => [0,6,7,7]
  | .kagii => [0,6,8,8]
  | .kagjj => [0,6,9,9]
  | .kagkk => [0,6,10,10]
  | .kahhj => [0,7,7,9]
  | .kahik => [0,7,8,10]
  | .kaiij => [0,8,8,9]
  | .kajjj => [0,9,9,9]
  | .kajkk => [0,9,10,10]
  | .kbbgg => [1,1,6,6]
  | .kbbgj => [1,1,6,9]
  | .kbbhh => [1,1,7,7]
  | .kbbii => [1,1,8,8]
  | .kbbjj => [1,1,9,9]
  | .kbbkk => [1,1,10,10]
  | .kbcgk => [1,2,6,10]
  | .kbchi => [1,2,7,8]
  | .kbcjk => [1,2,9,10]
  | .kbdgh => [1,3,6,7]
  | .kbdhj => [1,3,7,9]
  | .kbdik => [1,3,8,10]
  | .kbegi => [1,4,6,8]
  | .kbehk => [1,4,7,10]
  | .kbeij => [1,4,8,9]
  | .kbggh => [1,6,6,7]
  | .kbghj => [1,6,7,9]
  | .kbgik => [1,6,8,10]
  | .kbhhh => [1,7,7,7]
  | .kbhii => [1,7,8,8]
  | .kbhjj => [1,7,9,9]
  | .kbhkk => [1,7,10,10]
  | .kbijk => [1,8,9,10]
  | .kccgg => [2,2,6,6]
  | .kccgj => [2,2,6,9]
  | .kcchh => [2,2,7,7]
  | .kccii => [2,2,8,8]
  | .kccjj => [2,2,9,9]
  | .kcckk => [2,2,10,10]
  | .kcdgi => [2,3,6,8]
  | .kcdhk => [2,3,7,10]
  | .kcdij => [2,3,8,9]
  | .kcegh => [2,4,6,7]
  | .kcehj => [2,4,7,9]
  | .kceik => [2,4,8,10]
  | .kcggi => [2,6,6,8]
  | .kcghk => [2,6,7,10]
  | .kcgij => [2,6,8,9]
  | .kchhi => [2,7,7,8]
  | .kchjk => [2,7,9,10]
  | .kciii => [2,8,8,8]
  | .kcijj => [2,8,9,9]
  | .kcikk => [2,8,10,10]
  | .kddgg => [3,3,6,6]
  | .kddgj => [3,3,6,9]
  | .kddhh => [3,3,7,7]
  | .kddii => [3,3,8,8]
  | .kddjj => [3,3,9,9]
  | .kddkk => [3,3,10,10]
  | .kdegk => [3,4,6,10]
  | .kdehi => [3,4,7,8]
  | .kdejk => [3,4,9,10]
  | .kdggg => [3,6,6,6]
  | .kdggj => [3,6,6,9]
  | .kdghh => [3,6,7,7]
  | .kdgii => [3,6,8,8]
  | .kdgjj => [3,6,9,9]
  | .kdgkk => [3,6,10,10]
  | .kdhhj => [3,7,7,9]
  | .kdhik => [3,7,8,10]
  | .kdiij => [3,8,8,9]
  | .kdjjj => [3,9,9,9]
  | .kdjkk => [3,9,10,10]
  | .keegg => [4,4,6,6]
  | .keegj => [4,4,6,9]
  | .keehh => [4,4,7,7]
  | .keeii => [4,4,8,8]
  | .keejj => [4,4,9,9]
  | .keekk => [4,4,10,10]
  | .keggk => [4,6,6,10]
  | .keghi => [4,6,7,8]
  | .kegjk => [4,6,9,10]
  | .kehhk => [4,7,7,10]
  | .kehij => [4,7,8,9]
  | .keiik => [4,8,8,10]
  | .kejjk => [4,9,9,10]
  | .kekkk => [4,10,10,10]
  | .kgggg => [6,6,6,6]
  | .kgggj => [6,6,6,9]
  | .kgghh => [6,6,7,7]
  | .kggii => [6,6,8,8]
  | .kggjj => [6,6,9,9]
  | .kggkk => [6,6,10,10]
  | .kghhj => [6,7,7,9]
  | .kghik => [6,7,8,10]
  | .kgiij => [6,8,8,9]
  | .kgjjj => [6,9,9,9]
  | .kgjkk => [6,9,10,10]
  | .khhhh => [7,7,7,7]
  | .khhii => [7,7,8,8]
  | .khhjj => [7,7,9,9]
  | .khhkk => [7,7,10,10]
  | .khijk => [7,8,9,10]
  | .kiiii => [8,8,8,8]
  | .kiijj => [8,8,9,9]
  | .kiikk => [8,8,10,10]
  | .kjjjj => [9,9,9,9]
  | .kjjkk => [9,9,10,10]
  | .kkkkk => [10,10,10,10]

def initial (k : Key) : ℤ := if (indices k).all (· == 99) then 1 else 0

end Cov

end Uni

end
end Landau.Sharp.Digits
