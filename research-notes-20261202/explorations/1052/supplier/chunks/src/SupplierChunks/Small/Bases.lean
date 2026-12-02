import Mathlib.Data.Nat.Notation

namespace OMA.Surviving139

def bases0 : List ℕ := [2, 17, 31, 61, 67, 127]

def bases1 : List ℕ := [139, 271, 277, 487, 541, 577]

def bases2 : List ℕ := [991, 1087, 1153, 1951, 2143, 2311]

def bases3 : List ℕ := [3967, 4153, 4327, 4447, 4621, 7687]

def bases4 : List ℕ := [7873, 7927, 7933, 8191, 8431, 8863]

def bases5 : List ℕ := [8893, 9241, 15373, 15493, 15583, 15607]

def bases6 : List ℕ := [16381, 17791, 18223, 18427, 18481, 31231]

def bases7 : List ℕ := [32257, 33223, 34303, 34471, 34543, 34687]

def bases8 : List ℕ := [35257, 35911, 36313, 36787, 37117, 59581]

def bases9 : List ℕ := [61441, 62983, 63463, 63487, 64513, 65257]

def bases10 : List ℕ := [66463, 67447, 68071, 69247, 70393, 71143]

def bases11 : List ℕ := [71167, 71671, 71821, 72493, 73951, 75337]

def bases12 : List ℕ := [77317, 78607, 80341, 117241, 123007, 126943]

def bases13 : List ℕ := [130513, 130783, 131071, 132247, 132667, 137413]

def bases14 : List ℕ := [138493, 141223, 142327, 143281, 145723, 147151]

def bases15 : List ℕ := [147583, 148471, 153457, 154501, 156943, 160681]

def multipliers : List ℕ :=
  bases0 ++ (bases1 ++ (bases2 ++ (bases3 ++ (bases4 ++ (bases5 ++ (bases6 ++ (bases7 ++ (bases8 ++ (bases9 ++ (bases10 ++ (bases11 ++ (bases12 ++ (bases13 ++ (bases14 ++ (bases15)))))))))))))))

end OMA.Surviving139
