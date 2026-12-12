module

public import OAI.NumberTheory.Transcendence.Deep.Absolute.ArPair
public import OAI.NumberTheory.Transcendence.Deep.Absolute.ArSpace
public import OAI.NumberTheory.Transcendence.Deep.Absolute.Centers

/-! Arithmetic pair centers. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Deep.ArPair

open AlgebraicGeometry CategoryTheory

variable {B k : Type} [CommRing B] [Field k]

lemma hc {ι : B →+* k} (P : ArPair ι) :
    HasCenter ((arSpace ι).obj P.X) .small P.j :=
  .ofProper (X := (arSpace ι).obj P.X) P.j P.Y.π (𝟙 (Sp B))
    (P.comm.trans (Category.comp_id _).symm)

@[implicit_reducible]
def centers (ι : B →+* k) :
    Centers (left ι ⋙ arSpace ι) .small (right ι ⋙ SFT.forget _) where
  j := j
  comm f := f.comm.symm
  hc := hc

end OAI.NumberTheory.Transcendence.Deep.ArPair
