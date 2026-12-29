module
public import Sharp.Crate29Alpha
public import Sharp.Crate29Beta
public import Sharp.Crate29Gamma
public import Sharp.Crate29Delta
@[expose] public section
namespace Landau.Sharp
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Crate

open Splice (ID)
namespace Catalog

def blank : Record := ⟨⟨1,[],[],[],[]⟩,0,0,1,0⟩

def hot (i : ID) : Record :=
  if i.val < 56 then
    if i.val < 28 then
      if i.val < 14 then
        if i.val < 7 then
          if i.val < 3 then
            if i.val < 1 then
              m0
            else
              if i.val < 2 then
                m1
              else
                m2
          else
            if i.val < 5 then
              if i.val < 4 then
                m3
              else
                m4
            else
              if i.val < 6 then
                m5
              else
                m6
        else
          if i.val < 10 then
            if i.val < 8 then
              m7
            else
              if i.val < 9 then
                m8
              else
                m9
          else
            if i.val < 12 then
              if i.val < 11 then
                m10
              else
                m11
            else
              if i.val < 13 then
                m12
              else
                m13
      else
        if i.val < 21 then
          if i.val < 17 then
            if i.val < 15 then
              m14
            else
              if i.val < 16 then
                m15
              else
                m16
          else
            if i.val < 19 then
              if i.val < 18 then
                m17
              else
                m18
            else
              if i.val < 20 then
                m19
              else
                m20
        else
          if i.val < 24 then
            if i.val < 22 then
              m21
            else
              if i.val < 23 then
                m22
              else
                m23
          else
            if i.val < 26 then
              if i.val < 25 then
                m24
              else
                m25
            else
              if i.val < 27 then
                m26
              else
                m27
    else
      if i.val < 42 then
        if i.val < 35 then
          if i.val < 31 then
            if i.val < 29 then
              m28
            else
              if i.val < 30 then
                m29
              else
                m30
          else
            if i.val < 33 then
              if i.val < 32 then
                m31
              else
                m32
            else
              if i.val < 34 then
                m33
              else
                m34
        else
          if i.val < 38 then
            if i.val < 36 then
              m35
            else
              if i.val < 37 then
                m36
              else
                m37
          else
            if i.val < 40 then
              if i.val < 39 then
                m38
              else
                m39
            else
              if i.val < 41 then
                m40
              else
                m41
      else
        if i.val < 49 then
          if i.val < 45 then
            if i.val < 43 then
              m42
            else
              if i.val < 44 then
                m43
              else
                m44
          else
            if i.val < 47 then
              if i.val < 46 then
                m45
              else
                m46
            else
              if i.val < 48 then
                m47
              else
                m48
        else
          if i.val < 52 then
            if i.val < 50 then
              m49
            else
              if i.val < 51 then
                m50
              else
                m51
          else
            if i.val < 54 then
              if i.val < 53 then
                m52
              else
                m53
            else
              if i.val < 55 then
                m54
              else
                m55
  else
    if i.val < 84 then
      if i.val < 70 then
        if i.val < 63 then
          if i.val < 59 then
            if i.val < 57 then
              m56
            else
              if i.val < 58 then
                m57
              else
                m58
          else
            if i.val < 61 then
              if i.val < 60 then
                m59
              else
                m60
            else
              if i.val < 62 then
                m61
              else
                m62
        else
          if i.val < 66 then
            if i.val < 64 then
              m63
            else
              if i.val < 65 then
                m64
              else
                m65
          else
            if i.val < 68 then
              if i.val < 67 then
                m66
              else
                m67
            else
              if i.val < 69 then
                m68
              else
                m69
      else
        if i.val < 77 then
          if i.val < 73 then
            if i.val < 71 then
              m70
            else
              if i.val < 72 then
                m71
              else
                m72
          else
            if i.val < 75 then
              if i.val < 74 then
                m73
              else
                m74
            else
              if i.val < 76 then
                m75
              else
                m76
        else
          if i.val < 80 then
            if i.val < 78 then
              m77
            else
              if i.val < 79 then
                m78
              else
                m79
          else
            if i.val < 82 then
              if i.val < 81 then
                m80
              else
                m81
            else
              if i.val < 83 then
                m82
              else
                m83
    else
      if i.val < 98 then
        if i.val < 91 then
          if i.val < 87 then
            if i.val < 85 then
              m84
            else
              if i.val < 86 then
                m85
              else
                m86
          else
            if i.val < 89 then
              if i.val < 88 then
                m87
              else
                m88
            else
              if i.val < 90 then
                m89
              else
                m90
        else
          if i.val < 94 then
            if i.val < 92 then
              m91
            else
              if i.val < 93 then
                m92
              else
                m93
          else
            if i.val < 96 then
              if i.val < 95 then
                m94
              else
                m95
            else
              if i.val < 97 then
                m96
              else
                m97
      else
        if i.val < 105 then
          if i.val < 101 then
            if i.val < 99 then
              m98
            else
              if i.val < 100 then
                m99
              else
                m100
          else
            if i.val < 103 then
              if i.val < 102 then
                m101
              else
                m102
            else
              if i.val < 104 then
                m103
              else
                m104
        else
          if i.val < 109 then
            if i.val < 107 then
              if i.val < 106 then
                m105
              else
                m106
            else
              if i.val < 108 then
                m107
              else
                m108
          else
            if i.val < 111 then
              if i.val < 110 then
                m109
              else
                m110
            else
              if i.val < 112 then
                m111
              else
                m112

def cold (i : ID) : Record :=
  if i.val < 56 then
    if i.val < 28 then
      if i.val < 14 then
        if i.val < 7 then
          if i.val < 3 then
            if i.val < 1 then
              blank
            else
              if i.val < 2 then
                blank
              else
                blank
          else
            if i.val < 5 then
              if i.val < 4 then
                blank
              else
                blank
            else
              if i.val < 6 then
                blank
              else
                blank
        else
          if i.val < 10 then
            if i.val < 8 then
              blank
            else
              if i.val < 9 then
                blank
              else
                blank
          else
            if i.val < 12 then
              if i.val < 11 then
                blank
              else
                blank
            else
              if i.val < 13 then
                blank
              else
                blank
      else
        if i.val < 21 then
          if i.val < 17 then
            if i.val < 15 then
              blank
            else
              if i.val < 16 then
                blank
              else
                blank
          else
            if i.val < 19 then
              if i.val < 18 then
                blank
              else
                blank
            else
              if i.val < 20 then
                blank
              else
                blank
        else
          if i.val < 24 then
            if i.val < 22 then
              blank
            else
              if i.val < 23 then
                blank
              else
                blank
          else
            if i.val < 26 then
              if i.val < 25 then
                blank
              else
                blank
            else
              if i.val < 27 then
                blank
              else
                blank
    else
      if i.val < 42 then
        if i.val < 35 then
          if i.val < 31 then
            if i.val < 29 then
              blank
            else
              if i.val < 30 then
                blank
              else
                blank
          else
            if i.val < 33 then
              if i.val < 32 then
                blank
              else
                blank
            else
              if i.val < 34 then
                blank
              else
                blank
        else
          if i.val < 38 then
            if i.val < 36 then
              blank
            else
              if i.val < 37 then
                blank
              else
                blank
          else
            if i.val < 40 then
              if i.val < 39 then
                blank
              else
                blank
            else
              if i.val < 41 then
                blank
              else
                blank
      else
        if i.val < 49 then
          if i.val < 45 then
            if i.val < 43 then
              blank
            else
              if i.val < 44 then
                blank
              else
                blank
          else
            if i.val < 47 then
              if i.val < 46 then
                blank
              else
                blank
            else
              if i.val < 48 then
                blank
              else
                blank
        else
          if i.val < 52 then
            if i.val < 50 then
              blank
            else
              if i.val < 51 then
                blank
              else
                ⟨⟨116640000000000,[30240000000000,-7560000000000,1080000000000],[8064900000000,-3281580000000,611820000000,-55620000000],[1428586722000,-812161386000,203374530000,-28835262000,1909620000],[210109547560,-154370636017,49875338461,-9387617657,1054481555,-54636350]⟩,3,1,8467,Quota.frac 138358127 300000000⟩
          else
            if i.val < 54 then
              if i.val < 53 then
                ⟨⟨6480000000000,[2700000000000,-540000000000],[482040000000,-166860000000,18540000000],[64449675000,-31986135000,6206265000,-477405000],[7625049006,-4981742393,1357166934,-186856317,10927270]⟩,2,1,4265,Quota.frac 310549477 500000000⟩
              else
                ⟨⟨216000000000,[216000000000],[18540000000,-3708000000],[1655004000,-572886000,63654000],[147518145,-73212709,14205451,-1092727]⟩,1,1,1750,Quota.frac 1114701727 1000000000⟩
            else
              if i.val < 55 then
                ⟨⟨19595520000000000,[2918160000000000,-371952000000000,27216000000000,51408000000000],[802628736000000,-298113312000000,31562496000000,6091008000000,-4914336000000],[145900102756000,-85037712580000,17788916584000,-785447924000,-916660036000,283811968000],[21937409137499,-17123878953425,5309573605724,-743744963464,-66198494387,69286540889,-12758680452]⟩,5,1,7771,Quota.frac 3338903743211 13608000000000⟩
              else
                ⟨⟨9797760000000000,[2290680000000000,-317520000000000,-158760000000000],[428351868000000,-168895692000000,3036852000000,11602332000000],[59480207220000,-34889202978000,6646241448000,857737650000,-544496316000],[7258878373754,-5543934043595,1693907149955,-140857973935,-74216925113,20667838478]⟩,4,1,4622,Quota.frac 349599709191683 979776000000000⟩
  else
    if i.val < 84 then
      if i.val < 70 then
        if i.val < 63 then
          if i.val < 59 then
            if i.val < 57 then
              ⟨⟨58320000000000,[35640000000000,6480000000000],[3170340000000,-1168020000000,-333720000000],[296659467000,-158402979000,21196782000,12221568000],[27488640412,-18612418991,5317209582,53543623,-382454450]⟩,3,1,2612,Quota.frac 7888735843843 9720000000000⟩
            else
              if i.val < 58 then
                ⟨⟨19595520000000000,[-1678320000000000,861840000000000,90720000000000],[-326656260000000,255796380000000,-67044348000000,-10356444000000],[-46562455422000,46944761346000,-20087101818000,2562519078000,663020064000],[-5777478214397,7084761068120,-3874779345644,1053565849774,-42696122071,-31971006566]⟩,4,1,3120,Quota.frac 856354635333643 4898880000000000⟩
              else
                ⟨⟨466560000000000,[-168480000000000,-12960000000000],[-14516820000000,10679040000000,1168020000000],[-1359076554000,1366333110000,-387843822000,-60916878000],[-126182650325,155288526697,-72542867349,9586493971,2476119382]⟩,3,1,2186,Quota.frac 52836031755431 116640000000000⟩
          else
            if i.val < 61 then
              if i.val < 60 then
                ⟨⟨1080000000000,[540000000000],[61800000000,-12360000000],[6948895000,-2333980000,265225000],[748517995,-357321729,68841801,-5463635]⟩,2,1,1644,Quota.frac 578600227 1000000000⟩
              else
                ⟨⟨9797760000000000,[2517480000000000,952560000000000,68040000000000],[236017908000000,-65642724000000,-54429732000000,-5061420000000],[23903922966000,-10697436624000,-466520166000,2041638396000,245067900000],[2381055411181,-1406229283573,260472242263,132859212295,-58355992708,-9613812146]⟩,4,1,1436,Quota.frac 1970417478003083 4898880000000000⟩
            else
              if i.val < 62 then
                blank
              else
                blank
        else
          if i.val < 66 then
            if i.val < 64 then
              blank
            else
              if i.val < 65 then
                blank
              else
                blank
          else
            if i.val < 68 then
              if i.val < 67 then
                blank
              else
                blank
            else
              if i.val < 69 then
                blank
              else
                blank
      else
        if i.val < 77 then
          if i.val < 73 then
            if i.val < 71 then
              blank
            else
              if i.val < 72 then
                blank
              else
                blank
          else
            if i.val < 75 then
              if i.val < 74 then
                blank
              else
                blank
            else
              if i.val < 76 then
                blank
              else
                blank
        else
          if i.val < 80 then
            if i.val < 78 then
              blank
            else
              if i.val < 79 then
                blank
              else
                blank
          else
            if i.val < 82 then
              if i.val < 81 then
                blank
              else
                blank
            else
              if i.val < 83 then
                blank
              else
                blank
    else
      if i.val < 98 then
        if i.val < 91 then
          if i.val < 87 then
            if i.val < 85 then
              blank
            else
              if i.val < 86 then
                ⟨⟨108000000000,[108000000000],[0],[95481000,95481000],[5463635,4370908,-1092727]⟩,0,0,77,Quota.frac 10820188927 10800000000⟩
              else
                ⟨⟨72000000000,[0],[3708000000],[318270000,-63654000],[28410902,-9834543,1092727]⟩,1,1,656,Quota.frac 114701727 2000000000⟩
          else
            if i.val < 89 then
              if i.val < 88 then
                ⟨⟨466560000000000,[129600000000000,-25920000000000],[14183100000000,-8009280000000,1835460000000],[1485875322000,-1097076690000,380969190000,-88415406000],[148710310157,-134845789981,56768260377,-17309888407,3490170038]⟩,3,1,2938,Quota.frac 9411589559 24000000000⟩
              else
                ⟨⟨38880000000000,[19440000000000],[259560000000,-482040000000,-74160000000],[35964510000,14322150000,15276960000,2546160000],[2177804911,17483632,-376990815,-415236260,-74305436]⟩,2,0,680,Quota.frac 3387821933509 6480000000000⟩
            else
              if i.val < 90 then
                ⟨⟨233280000000000,[-12960000000000,-12960000000000],[7286220000000,1891080000000,611820000000],[640104624000,-248632524000,-87078672000,-23297364000],[59769981446,-33995829697,3602720919,2549332091,772557989]⟩,3,1,853,Quota.frac 18404461803071 116640000000000⟩
              else
                ⟨⟨4898880000000000,[1655640000000000,453600000000000,22680000000000],[186338124000000,-51159276000000,-29200500000000,-1946700000000],[21307985538000,-9402141378000,-37428552000,1178108232000,100700628000],[2335735651583,-1386495726680,242617083083,81156834290,-36508009070,-4102097158]⟩,4,1,2152,Quota.frac 304584697466233 612360000000000⟩
        else
          if i.val < 94 then
            if i.val < 92 then
              ⟨⟨6480000000000,[3240000000000],[-37080000000,-148320000000],[1113945000,795675000,5410590000],[187949044,114736335,108179973,-172650866]⟩,2,1,1710,Quota.frac 190739095901 360000000000⟩
            else
              if i.val < 93 then
                ⟨⟨466560000000000,[-90720000000000,-12960000000000],[4282740000000,7230600000000,945540000000],[203183568000,56142828000,-270402192000,-40865868000],[14998770802,1679521399,-11529362577,7468789045,1430379643]⟩,3,1,559,Quota.frac 58373290639733 233280000000000⟩
              else
                blank
          else
            if i.val < 96 then
              if i.val < 95 then
                blank
              else
                blank
            else
              if i.val < 97 then
                blank
              else
                blank
      else
        if i.val < 105 then
          if i.val < 101 then
            if i.val < 99 then
              blank
            else
              if i.val < 100 then
                blank
              else
                blank
          else
            if i.val < 103 then
              if i.val < 102 then
                blank
              else
                blank
            else
              if i.val < 104 then
                blank
              else
                blank
        else
          if i.val < 109 then
            if i.val < 107 then
              if i.val < 106 then
                blank
              else
                blank
            else
              if i.val < 108 then
                ⟨⟨12960000000000,[6480000000000],[-407880000000,-185400000000],[16231770000,21960630000,5728860000],[623947117,-72119982,-619576209,-159538142]⟩,2,1,766,Quota.frac 15819280981 28800000000⟩
              else
                blank
          else
            if i.val < 111 then
              if i.val < 110 then
                blank
              else
                blank
            else
              if i.val < 112 then
                blank
              else
                blank

def grid (b : Bool) : ID → Record := if b then cold else hot

end Catalog

end Crate
end
end Landau.Sharp
