module

public import OAI.NumberTheory.Langlands.RawPP.Height
public import OAI.NumberTheory.Langlands.PPHom

@[expose] public section

namespace OAI.NumberTheory.Langlands.RawPP.Height

variable {C : Ac} {S T : RawPP C}

def comp (h : T.Height) (f : S.Hom T) : S.Height where
  val p := h (f p)
  bot := by simp
  top := by simp
  graph g := by simpa [RawPP.graph] using h.graph g
  add p q := by simpa [RawPP.prod] using h.add (f p) (f q)
  submod p q := by simpa using h.submod (f p) (f q)

@[simp] theorem comp_val (h : T.Height) (f : S.Hom T) {X} (p : S.pred X) :
    h.comp f p = h (f p) := rfl

end OAI.NumberTheory.Langlands.RawPP.Height

