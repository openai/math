module

public import OAI.NumberTheory.Langlands.LatticeModifications.Marker

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open AG _root_.CategoryTheory

namespace Profile

variable {n : ℕ} {E : Type} {P : Profile n E} {a : Mosaic P.word}
variable {k : Type} [CommRing k] {J : Type}

def Marker.deskP (z : P.Marker a k) (idx : P.Panel ≃ J) (j : J) : QC.Line z.C :=
  (P.castLine a k (idx.symm j)).pull z.ι

def deskQ (P : Profile n E) (idx : P.Panel ≃ J) {a : Mosaic P.word}
    (I : QC (P.castSpace a k)) : Option J → QC.Line (ProjB I)
  | some j => (P.castLine a k (idx.symm j)).pull (Grass.π I 1)
  | none => (ProjB.O1 I).dual

end Profile
end OAI.NumberTheory.Langlands.LatticeModifications

