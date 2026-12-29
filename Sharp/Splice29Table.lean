module
public import Sharp.Splice29ProofA
public import Sharp.Splice29ProofB
public import Sharp.Splice29ProofC
public import Sharp.Splice29ProofD
public import Sharp.Splice29ProofE
public import Sharp.Splice29ProofF
public import Sharp.Splice29ProofG
public import Sharp.Splice29ProofH
public import Sharp.Splice29ProofI
public import Mathlib.Tactic.FinCases
@[expose] public section
namespace Landau.Sharp
open Set Filter Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Splice

def tickets (i : ID) : List (Ticket ID) :=
  if i.val < 56 then
    if i.val < 28 then
      if i.val < 14 then
        if i.val < 7 then
          if i.val < 3 then
            if i.val < 1 then
              list0
            else
              if i.val < 2 then
                list1
              else
                list2
          else
            if i.val < 5 then
              if i.val < 4 then
                list3
              else
                list4
            else
              if i.val < 6 then
                list5
              else
                list6
        else
          if i.val < 10 then
            if i.val < 8 then
              list7
            else
              if i.val < 9 then
                list8
              else
                list9
          else
            if i.val < 12 then
              if i.val < 11 then
                list10
              else
                list11
            else
              if i.val < 13 then
                list12
              else
                list13
      else
        if i.val < 21 then
          if i.val < 17 then
            if i.val < 15 then
              list14
            else
              if i.val < 16 then
                list15
              else
                list16
          else
            if i.val < 19 then
              if i.val < 18 then
                list17
              else
                list18
            else
              if i.val < 20 then
                list19
              else
                list20
        else
          if i.val < 24 then
            if i.val < 22 then
              list21
            else
              if i.val < 23 then
                list22
              else
                list23
          else
            if i.val < 26 then
              if i.val < 25 then
                list24
              else
                list25
            else
              if i.val < 27 then
                list26
              else
                list27
    else
      if i.val < 42 then
        if i.val < 35 then
          if i.val < 31 then
            if i.val < 29 then
              list28
            else
              if i.val < 30 then
                list29
              else
                list30
          else
            if i.val < 33 then
              if i.val < 32 then
                list31
              else
                list32
            else
              if i.val < 34 then
                list33
              else
                list34
        else
          if i.val < 38 then
            if i.val < 36 then
              list35
            else
              if i.val < 37 then
                list36
              else
                list37
          else
            if i.val < 40 then
              if i.val < 39 then
                list38
              else
                list39
            else
              if i.val < 41 then
                list40
              else
                list41
      else
        if i.val < 49 then
          if i.val < 45 then
            if i.val < 43 then
              list42
            else
              if i.val < 44 then
                list43
              else
                list44
          else
            if i.val < 47 then
              if i.val < 46 then
                list45
              else
                list46
            else
              if i.val < 48 then
                list47
              else
                list48
        else
          if i.val < 52 then
            if i.val < 50 then
              list49
            else
              if i.val < 51 then
                list50
              else
                list51
          else
            if i.val < 54 then
              if i.val < 53 then
                list52
              else
                list53
            else
              if i.val < 55 then
                list54
              else
                list55
  else
    if i.val < 84 then
      if i.val < 70 then
        if i.val < 63 then
          if i.val < 59 then
            if i.val < 57 then
              list56
            else
              if i.val < 58 then
                list57
              else
                list58
          else
            if i.val < 61 then
              if i.val < 60 then
                list59
              else
                list60
            else
              if i.val < 62 then
                list61
              else
                list62
        else
          if i.val < 66 then
            if i.val < 64 then
              list63
            else
              if i.val < 65 then
                list64
              else
                list65
          else
            if i.val < 68 then
              if i.val < 67 then
                list66
              else
                list67
            else
              if i.val < 69 then
                list68
              else
                list69
      else
        if i.val < 77 then
          if i.val < 73 then
            if i.val < 71 then
              list70
            else
              if i.val < 72 then
                list71
              else
                list72
          else
            if i.val < 75 then
              if i.val < 74 then
                list73
              else
                list74
            else
              if i.val < 76 then
                list75
              else
                list76
        else
          if i.val < 80 then
            if i.val < 78 then
              list77
            else
              if i.val < 79 then
                list78
              else
                list79
          else
            if i.val < 82 then
              if i.val < 81 then
                list80
              else
                list81
            else
              if i.val < 83 then
                list82
              else
                list83
    else
      if i.val < 98 then
        if i.val < 91 then
          if i.val < 87 then
            if i.val < 85 then
              list84
            else
              if i.val < 86 then
                list85
              else
                list86
          else
            if i.val < 89 then
              if i.val < 88 then
                list87
              else
                list88
            else
              if i.val < 90 then
                list89
              else
                list90
        else
          if i.val < 94 then
            if i.val < 92 then
              list91
            else
              if i.val < 93 then
                list92
              else
                list93
          else
            if i.val < 96 then
              if i.val < 95 then
                list94
              else
                list95
            else
              if i.val < 97 then
                list96
              else
                list97
      else
        if i.val < 105 then
          if i.val < 101 then
            if i.val < 99 then
              list98
            else
              if i.val < 100 then
                list99
              else
                list100
          else
            if i.val < 103 then
              if i.val < 102 then
                list101
              else
                list102
            else
              if i.val < 104 then
                list103
              else
                list104
        else
          if i.val < 109 then
            if i.val < 107 then
              if i.val < 106 then
                list105
              else
                list106
            else
              if i.val < 108 then
                list107
              else
                list108
          else
            if i.val < 111 then
              if i.val < 110 then
                list109
              else
                list110
            else
              if i.val < 112 then
                list111
              else
                list112

theorem checked (i : ID) : validRow book (book i) (tickets i) = true := by
  fin_cases i
  · exact valid0
  · exact valid1
  · exact valid2
  · exact valid3
  · exact valid4
  · exact valid5
  · exact valid6
  · exact valid7
  · exact valid8
  · exact valid9
  · exact valid10
  · exact valid11
  · exact valid12
  · exact valid13
  · exact valid14
  · exact valid15
  · exact valid16
  · exact valid17
  · exact valid18
  · exact valid19
  · exact valid20
  · exact valid21
  · exact valid22
  · exact valid23
  · exact valid24
  · exact valid25
  · exact valid26
  · exact valid27
  · exact valid28
  · exact valid29
  · exact valid30
  · exact valid31
  · exact valid32
  · exact valid33
  · exact valid34
  · exact valid35
  · exact valid36
  · exact valid37
  · exact valid38
  · exact valid39
  · exact valid40
  · exact valid41
  · exact valid42
  · exact valid43
  · exact valid44
  · exact valid45
  · exact valid46
  · exact valid47
  · exact valid48
  · exact valid49
  · exact valid50
  · exact valid51
  · exact valid52
  · exact valid53
  · exact valid54
  · exact valid55
  · exact valid56
  · exact valid57
  · exact valid58
  · exact valid59
  · exact valid60
  · exact valid61
  · exact valid62
  · exact valid63
  · exact valid64
  · exact valid65
  · exact valid66
  · exact valid67
  · exact valid68
  · exact valid69
  · exact valid70
  · exact valid71
  · exact valid72
  · exact valid73
  · exact valid74
  · exact valid75
  · exact valid76
  · exact valid77
  · exact valid78
  · exact valid79
  · exact valid80
  · exact valid81
  · exact valid82
  · exact valid83
  · exact valid84
  · exact valid85
  · exact valid86
  · exact valid87
  · exact valid88
  · exact valid89
  · exact valid90
  · exact valid91
  · exact valid92
  · exact valid93
  · exact valid94
  · exact valid95
  · exact valid96
  · exact valid97
  · exact valid98
  · exact valid99
  · exact valid100
  · exact valid101
  · exact valid102
  · exact valid103
  · exact valid104
  · exact valid105
  · exact valid106
  · exact valid107
  · exact valid108
  · exact valid109
  · exact valid110
  · exact valid111
  · exact valid112

def matrix (i : ID) := row (book i) (tickets i)

#print axioms checked

end Splice
end
end Landau.Sharp
