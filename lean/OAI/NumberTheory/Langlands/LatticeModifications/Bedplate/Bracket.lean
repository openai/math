module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bedplate.Passport
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Licensed

/-!
# Widening with ancillary conditions for square arguments
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Bedplate

open CategoryTheory DG Widen Lab

variable {ι κ : Type} {L : Lab ι} {M : Lab κ}
    {G H : Graph} {S T U : Bedplate L G}

/-- An anchored bedplate with bounded prices. -/
structure Moored (S : Bedplate L G) (m : Seal.Mode) : Prop extends S.Anchored m where
  staff : S.venue.Staffed

structure Bracket (S T : Bedplate L G) (m : Seal.Mode) (r : ℝ)
    (θ : S.C ⟶ T.C) : Prop extends S.Widening T r θ where
  left : S.Moored m
  right : T.Moored m

namespace Bracket

variable {m : Seal.Mode} {S' T' : Bedplate M H} {r : ℝ} {θ : S.C ⟶ T.C}
    {θ' : S'.C ⟶ T'.C} {s : ℝ} {p : Route ι κ} {f : S.C ⟶ S'.C} {g : T.C ⟶ T'.C}
    (h : S.Bracket T m r θ)

include h

lemma passport : S.venue.Passport T.venue (.id ι) r θ :=
  letI := h.left.staff.finite
  h.toWidening.passport h.left.staff.bound.choose_spec h.right.staff.bound.choose_spec

lemma comm (k : S'.Bracket T' m r θ')
    (hp : T'.venue.P.Admits L p)
    (hf : S.venue.Passport S'.venue p s f)
    (hg : T.venue.Passport T'.venue p s g)
    (hb : Banded (T.gen.post g.h) ((S.gen.post f.h).post θ'.h)) :
    θ ≫ g = f ≫ θ' :=
  letI := k.left.staff.finite
  h.left.pass_comm h.toWidening
    h.left.staff.bound.choose_spec h.right.staff.bound.choose_spec k.toWidening
    k.left.staff.bound.choose_spec k.right.staff.bound.choose_spec k.right.complete hp hg hf
    (mul_comm ..) hb

lemma square (k : S'.Bracket T' m r θ')
    (hp : T'.venue.P.Admits L p)
    (hf : S.venue.Passport S'.venue p s f)
    (hg : T.venue.Passport T'.venue p s g)
    (e : G.Map H)
    (i : Nonempty (S.gen.post f.h ≅ S'.gen.pre e))
    (j : Nonempty (T.gen.post g.h ≅ T'.gen.pre e)) :
    θ ≫ g = f ≫ θ' :=
  h.comm k hp hf hg <| (k.toWidening.banded.pre e).of_iso j.some.symm
    ((Graph.Rep.postF θ'.h).mapIso i.some.symm)

end Bracket

end OAI.NumberTheory.Langlands.LatticeModifications.Bedplate
