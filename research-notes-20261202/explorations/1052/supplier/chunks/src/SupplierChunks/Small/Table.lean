import SupplierChunks.Small.Values00
import SupplierChunks.Small.Values01
import SupplierChunks.Small.Values02
import SupplierChunks.Small.Values03
import SupplierChunks.Small.Values04
import SupplierChunks.Shared.Lookup

namespace OMA.Surviving139
open OMA.Supplier139Shared

def blocks : List (ℕ × List ℕ) :=
  segment0 ++ (segment1 ++ (segment2 ++ (segment3 ++ (segment4))))

def smoothValues : List ℕ := blocks.flatMap Prod.snd

def valueTree : LookupTree :=
  (.fork 60512 (.fork 15097 (.fork 3902 (.fork 991 (.fork 127 (.leaf block0) (.fork 488 (.leaf block1) (.leaf block2))) (.fork 1156 (.leaf block3) (.fork 2164 (.leaf block4) (.leaf block5)))) (.fork 7933 (.fork 4318 (.leaf block6) (.fork 4624 (.leaf block7) (.leaf block8))) (.fork 8572 (.leaf block9) (.fork 8978 (.leaf block10) (.leaf block11))))) (.fork 31214 (.fork 17408 (.fork 15866 (.leaf block12) (.fork 16802 (.leaf block13) (.leaf block14))) (.fork 18427 (.leaf block15) (.fork 19601 (.leaf block16) (.leaf block17)))) (.fork 34624 (.fork 32674 (.leaf block18) (.fork 33697 (.leaf block19) (.leaf block20))) (.fork 36856 (.fork 35584 (.leaf block21) (.leaf block22)) (.fork 38642 (.leaf block23) (.leaf block24)))))) (.fork 128743 (.fork 71152 (.fork 66448 (.fork 62984 (.leaf block25) (.fork 65257 (.leaf block26) (.leaf block27))) (.fork 68072 (.leaf block28) (.fork 69479 (.leaf block29) (.leaf block30)))) (.fork 76313 (.fork 72829 (.leaf block31) (.fork 73924 (.leaf block32) (.leaf block33))) (.fork 122047 (.fork 80203 (.leaf block34) (.leaf block35)) (.fork 124928 (.leaf block36) (.leaf block37))))) (.fork 142304 (.fork 134899 (.fork 131056 (.leaf block38) (.fork 132896 (.leaf block39) (.leaf block40))) (.fork 137884 (.leaf block41) (.fork 140666 (.leaf block42) (.leaf block43)))) (.fork 147872 (.fork 143644 (.leaf block44) (.fork 146558 (.leaf block45) (.leaf block46))) (.fork 156367 (.fork 151181 (.leaf block47) (.leaf block48)) (.fork 160682 (.leaf block49) (.leaf block50)))))))

def closeAt (p : ℕ) : Bool := blocks.all fun row =>
  decide (200001 ≤ row.1*p) ||
    row.2.all fun j => decide (200001 ≤ j*p) || lookup valueTree (j*p)

end OMA.Surviving139
