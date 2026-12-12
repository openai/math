module

public import OAI.NumberTheory.Transcendence.Curves.Cover.Defs
public import OAI.NumberTheory.Transcendence.Eff.QuotDefs

/-! # Effective data for punctured lines -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective

variable {k : Type} [Field k] [ERep k]

instance : ERep (Curves.Line k) := .via Curves.Line.d

instance (L : Curves.Line k) : ERep L.R :=
  inferInstanceAs (ERep (Localization.Away L.d))

instance {R A M : Type*} [CommRing R] [CommRing A] [CommRing M] [Algebra R A]
    [ERep A] [ERep M] (ι : R →+* M) : ERep (Sol ι A) :=
  .via Sol.toRingHom

end OAI.NumberTheory.Transcendence.Effective
