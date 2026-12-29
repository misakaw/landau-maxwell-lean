module
public import Sharp.Splice29Point
@[expose] public section
namespace Landau.Sharp
open Set Filter Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Splice

/-- Labels for scalar monomials, closed cycles and paths on the
cold subspace. The order of matrix factors is encoded by their slots. -/
abbrev ID := Fin 113

def book (i : ID) : Diagram :=
  if i.val < 56 then
    if i.val < 28 then
      if i.val < 14 then
        if i.val < 7 then
          if i.val < 3 then
            if i.val < 1 then
              ⟨0,[]⟩
            else
              if i.val < 2 then
                ⟨1,[.C 0 0]⟩
              else
                ⟨1,[.D 0 0]⟩
          else
            if i.val < 5 then
              if i.val < 4 then
                ⟨2,[.C 0 0,.C 1 1]⟩
              else
                ⟨2,[.C 0 0,.D 1 1]⟩
            else
              if i.val < 6 then
                ⟨2,[.D 0 0,.D 1 1]⟩
              else
                ⟨3,[.C 0 0,.C 1 1,.C 2 2]⟩
        else
          if i.val < 10 then
            if i.val < 8 then
              ⟨3,[.C 0 0,.C 1 1,.D 2 2]⟩
            else
              if i.val < 9 then
                ⟨3,[.C 0 0,.D 1 1,.D 2 2]⟩
              else
                ⟨4,[.C 0 0,.C 1 1,.C 2 2,.C 3 3]⟩
          else
            if i.val < 12 then
              if i.val < 11 then
                ⟨4,[.C 0 0,.C 1 1,.C 2 2,.D 3 3]⟩
              else
                ⟨4,[.C 0 0,.C 1 1,.D 2 2,.D 3 3]⟩
            else
              if i.val < 13 then
                ⟨1,[.R 0,.R 0]⟩
              else
                ⟨1,[.R 0,.U 0]⟩
      else
        if i.val < 21 then
          if i.val < 17 then
            if i.val < 15 then
              ⟨2,[.C 0 0,.R 1,.R 1]⟩
            else
              if i.val < 16 then
                ⟨2,[.C 0 0,.R 1,.U 1]⟩
              else
                ⟨2,[.D 0 0,.R 1,.R 1]⟩
          else
            if i.val < 19 then
              if i.val < 18 then
                ⟨2,[.D 0 0,.R 1,.U 1]⟩
              else
                ⟨3,[.C 0 0,.C 1 1,.R 2,.R 2]⟩
            else
              if i.val < 20 then
                ⟨3,[.C 0 0,.C 1 1,.R 2,.U 2]⟩
              else
                ⟨3,[.C 0 0,.D 1 1,.R 2,.R 2]⟩
        else
          if i.val < 24 then
            if i.val < 22 then
              ⟨3,[.C 0 0,.D 1 1,.R 2,.U 2]⟩
            else
              if i.val < 23 then
                ⟨2,[.R 0,.R 0,.R 1,.R 1]⟩
              else
                ⟨2,[.R 0,.R 0,.R 1,.U 1]⟩
          else
            if i.val < 26 then
              if i.val < 25 then
                ⟨2,[.R 0,.U 0,.R 1,.U 1]⟩
              else
                ⟨2,[.R 0,.C 0 1,.R 1]⟩
            else
              if i.val < 27 then
                ⟨2,[.R 0,.C 0 1,.U 1]⟩
              else
                ⟨1,[.U 0,.U 0]⟩
    else
      if i.val < 42 then
        if i.val < 35 then
          if i.val < 31 then
            if i.val < 29 then
              ⟨2,[.U 0,.C 0 1,.U 1]⟩
            else
              if i.val < 30 then
                ⟨3,[.C 0 0,.R 1,.C 1 2,.R 2]⟩
              else
                ⟨3,[.C 0 0,.R 1,.C 1 2,.U 2]⟩
          else
            if i.val < 33 then
              if i.val < 32 then
                ⟨2,[.C 0 0,.U 1,.U 1]⟩
              else
                ⟨3,[.C 0 0,.U 1,.C 1 2,.U 2]⟩
            else
              if i.val < 34 then
                ⟨2,[.R 0,.D 0 1,.R 1]⟩
              else
                ⟨3,[.C 0 0,.R 1,.D 1 2,.R 2]⟩
        else
          if i.val < 38 then
            if i.val < 36 then
              ⟨3,[.D 0 0,.R 1,.C 1 2,.R 2]⟩
            else
              if i.val < 37 then
                ⟨3,[.D 0 0,.R 1,.D 1 2,.R 2]⟩
              else
                ⟨3,[.R 0,.C 0 1,.C 1 2,.R 2]⟩
          else
            if i.val < 40 then
              if i.val < 39 then
                ⟨3,[.R 0,.C 0 1,.D 1 2,.R 2]⟩
              else
                ⟨3,[.R 0,.C 0 1,.C 1 2,.U 2]⟩
            else
              if i.val < 41 then
                ⟨2,[.R 0,.D 0 1,.U 1]⟩
              else
                ⟨3,[.R 0,.D 0 1,.C 1 2,.U 2]⟩
      else
        if i.val < 49 then
          if i.val < 45 then
            if i.val < 43 then
              ⟨2,[.C 0 1,.C 1 0]⟩
            else
              if i.val < 44 then
                ⟨2,[.C 0 1,.D 1 0]⟩
              else
                ⟨3,[.C 0 1,.C 1 2,.C 2 0]⟩
          else
            if i.val < 47 then
              if i.val < 46 then
                ⟨3,[.C 0 1,.C 1 2,.D 2 0]⟩
              else
                ⟨2,[.D 0 1,.D 1 0]⟩
            else
              if i.val < 48 then
                ⟨3,[.C 0 1,.D 1 2,.D 2 0]⟩
              else
                ⟨4,[.C 0 1,.C 1 2,.C 2 3,.C 3 0]⟩
        else
          if i.val < 52 then
            if i.val < 50 then
              ⟨4,[.C 0 1,.C 1 2,.C 2 3,.D 3 0]⟩
            else
              if i.val < 51 then
                ⟨4,[.C 0 1,.D 1 2,.C 2 3,.D 3 0]⟩
              else
                ⟨0,[.H,.H]⟩
          else
            if i.val < 54 then
              if i.val < 53 then
                ⟨0,[.F,.H]⟩
              else
                ⟨0,[.F,.F]⟩
            else
              if i.val < 55 then
                ⟨1,[.C 0 0,.H,.H]⟩
              else
                ⟨1,[.C 0 0,.F,.H]⟩
  else
    if i.val < 84 then
      if i.val < 70 then
        if i.val < 63 then
          if i.val < 59 then
            if i.val < 57 then
              ⟨1,[.C 0 0,.F,.F]⟩
            else
              if i.val < 58 then
                ⟨1,[.J 0,.R 0,.H]⟩
              else
                ⟨1,[.J 0,.R 0,.F]⟩
          else
            if i.val < 61 then
              if i.val < 60 then
                ⟨1,[.J 0,.J 0]⟩
              else
                ⟨2,[.J 0,.C 0 1,.J 1]⟩
            else
              if i.val < 62 then
                ⟨3,[.D 0 0,.D 1 1,.R 2,.R 2]⟩
              else
                ⟨3,[.C 0 0,.C 1 1,.U 2,.U 2]⟩
        else
          if i.val < 66 then
            if i.val < 64 then
              ⟨3,[.C 0 0,.C 1 2,.C 2 1]⟩
            else
              if i.val < 65 then
                ⟨3,[.C 0 0,.C 1 2,.D 2 1]⟩
              else
                ⟨3,[.C 0 1,.C 1 0,.D 2 2]⟩
          else
            if i.val < 68 then
              if i.val < 67 then
                ⟨3,[.C 0 1,.D 1 0,.D 2 2]⟩
              else
                ⟨4,[.C 0 0,.C 1 1,.C 2 3,.C 3 2]⟩
            else
              if i.val < 69 then
                ⟨4,[.C 0 0,.C 1 1,.C 2 3,.D 3 2]⟩
              else
                ⟨4,[.C 0 0,.C 1 2,.C 2 1,.D 3 3]⟩
      else
        if i.val < 77 then
          if i.val < 73 then
            if i.val < 71 then
              ⟨3,[.D 0 0,.R 1,.C 1 2,.U 2]⟩
            else
              if i.val < 72 then
                ⟨3,[.C 0 0,.R 1,.D 1 2,.U 2]⟩
              else
                ⟨4,[.C 0 0,.C 1 2,.D 2 1,.D 3 3]⟩
          else
            if i.val < 75 then
              if i.val < 74 then
                ⟨3,[.C 0 1,.C 1 0,.R 2,.R 2]⟩
              else
                ⟨3,[.C 0 1,.C 1 0,.R 2,.U 2]⟩
            else
              if i.val < 76 then
                ⟨3,[.C 0 1,.D 1 0,.R 2,.R 2]⟩
              else
                ⟨3,[.C 0 1,.D 1 0,.R 2,.U 2]⟩
        else
          if i.val < 80 then
            if i.val < 78 then
              ⟨3,[.U 0,.C 0 1,.C 1 2,.U 2]⟩
            else
              if i.val < 79 then
                ⟨3,[.R 0,.D 0 1,.D 1 2,.R 2]⟩
              else
                ⟨4,[.C 0 0,.C 1 2,.C 2 3,.C 3 1]⟩
          else
            if i.val < 82 then
              if i.val < 81 then
                ⟨4,[.C 0 0,.C 1 2,.C 2 3,.D 3 1]⟩
              else
                ⟨3,[.C 0 0,.D 1 2,.D 2 1]⟩
            else
              if i.val < 83 then
                ⟨4,[.C 0 0,.C 1 2,.D 2 3,.D 3 1]⟩
              else
                ⟨4,[.C 0 1,.C 1 2,.C 2 0,.D 3 3]⟩
    else
      if i.val < 98 then
        if i.val < 91 then
          if i.val < 87 then
            if i.val < 85 then
              ⟨4,[.C 0 1,.C 1 2,.D 2 0,.D 3 3]⟩
            else
              if i.val < 86 then
                ⟨1,[.G 0,.G 0]⟩
              else
                ⟨1,[.G 0,.J 0]⟩
          else
            if i.val < 89 then
              if i.val < 88 then
                ⟨1,[.G 0,.R 0,.H]⟩
              else
                ⟨2,[.C 0 0,.G 1,.G 1]⟩
            else
              if i.val < 90 then
                ⟨2,[.C 0 0,.G 1,.J 1]⟩
              else
                ⟨2,[.C 0 0,.J 1,.J 1]⟩
        else
          if i.val < 94 then
            if i.val < 92 then
              ⟨1,[.G 0,.R 0,.F]⟩
            else
              if i.val < 93 then
                ⟨2,[.G 0,.C 0 1,.J 1]⟩
              else
                ⟨2,[.R 0,.R 0,.U 1,.U 1]⟩
          else
            if i.val < 96 then
              if i.val < 95 then
                ⟨4,[.C 0 1,.C 1 0,.D 2 2,.D 3 3]⟩
              else
                ⟨4,[.C 0 0,.C 1 1,.D 2 3,.D 3 2]⟩
            else
              if i.val < 97 then
                ⟨3,[.R 0,.C 0 1,.D 1 2,.U 2]⟩
              else
                ⟨4,[.C 0 1,.C 1 0,.C 2 3,.C 3 2]⟩
      else
        if i.val < 105 then
          if i.val < 101 then
            if i.val < 99 then
              ⟨4,[.C 0 1,.C 1 0,.C 2 3,.D 3 2]⟩
            else
              if i.val < 100 then
                ⟨4,[.C 0 1,.D 1 0,.C 2 3,.D 3 2]⟩
              else
                ⟨4,[.C 0 1,.C 1 2,.D 2 3,.D 3 0]⟩
          else
            if i.val < 103 then
              if i.val < 102 then
                ⟨0,[.a,.a]⟩
              else
                ⟨0,[.F,.a]⟩
            else
              if i.val < 104 then
                ⟨0,[.H,.a]⟩
              else
                ⟨1,[.C 0 0,.H,.a]⟩
        else
          if i.val < 109 then
            if i.val < 107 then
              if i.val < 106 then
                ⟨1,[.G 0,.R 0,.a]⟩
              else
                ⟨1,[.J 0,.R 0,.a]⟩
            else
              if i.val < 108 then
                ⟨2,[.G 0,.C 0 1,.G 1]⟩
              else
                ⟨1,[.C 0 0,.a,.a]⟩
          else
            if i.val < 111 then
              if i.val < 110 then
                ⟨1,[.C 0 0,.F,.a]⟩
              else
                ⟨3,[.C 0 1,.C 1 0,.U 2,.U 2]⟩
            else
              if i.val < 112 then
                ⟨3,[.D 0 1,.D 1 0,.R 2,.R 2]⟩
              else
                ⟨4,[.C 0 1,.C 1 0,.D 2 3,.D 3 2]⟩

example : (book 0).word = [] := by rfl

end Splice
end
end Landau.Sharp
