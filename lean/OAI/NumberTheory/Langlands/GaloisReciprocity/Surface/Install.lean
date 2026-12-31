module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.SlotLaw

/-!
# Installing new lenses in a surface
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

namespace Surface

variable {K : Sky} {S : Static}

abbrev Lenses (F : Surface K S) :=
  Shot → ∀ X Y, Sight (F.slot X) (F.slot Y)

@[instance_reducible] def install (F : Surface K S) (l : F.Lenses) : Surface K S :=
  { F with lens := l }

theorem SlotLaw.install {F : Surface K S} (h : F.SlotLaw) (l : F.Lenses) :
    (F.install l).SlotLaw :=
  { h with }

end Surface
end OAI.NumberTheory.Langlands.GaloisReciprocity
